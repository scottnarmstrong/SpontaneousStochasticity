module

public import SpontaneousStochasticity.Threshold.Smallness
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
import SpontaneousStochasticity.Shell.Actions
import Algsuperdiff.Section5.Support.DisplacementScale

/-! # The translated exit threshold and its exponential tails -/

public section

namespace SpontaneousStochasticity.Threshold

open Homogenization MeasureTheory Filter Set Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Topology

/-- The factor multiplying (3^Y) in the paper's exit threshold. -/
@[expose] noncomputable def exitThresholdCoefficient (delta gamma : ℝ) : ℝ :=
  16 * delta ^ (-(1 - gamma)⁻¹ : ℝ)

/-- The threshold at a depth (Y), with infinite depth giving infinite threshold. -/
@[expose] noncomputable def exitThreshold (delta gamma : ℝ) (Y : ℕ∞) : ℝ≥0∞ :=
  if Y = ⊤ then ⊤ else ENNReal.ofReal (exitThresholdCoefficient delta gamma * (3 : ℝ) ^ Y.toNat)

/-- The threshold formula at every finite depth. -/
theorem exitThreshold_natCast (delta gamma : ℝ) (N : ℕ) :
    exitThreshold delta gamma (N : ℕ∞) =
      ENNReal.ofReal (exitThresholdCoefficient delta gamma * (3 : ℝ) ^ N) := by
  simp [exitThreshold]

/-- Measurability of the threshold as a function of depth. -/
theorem measurable_exitThreshold (delta gamma : ℝ) : Measurable (exitThreshold delta gamma) :=
  measurable_of_countable _

/-- Translation covariance of depth gives equality of the threshold laws. -/
theorem map_exitThreshold_translate {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (delta : ℝ) (Y : Vec d → ShellSequence d → ℕ∞) (hY : ∀ z, Measurable (Y z))
    (htrans : ∀ z j, Y z j = Y 0 (ShellField.translateSequence z j)) (z : Vec d) :
    P.toMeasure.map (fun j => exitThreshold delta gamma (Y z j)) =
      P.toMeasure.map (fun j => exitThreshold delta gamma (Y 0 j)) := by
  have ht := Shell.measurePreserving_translate hP z
  have he : (fun j => exitThreshold delta gamma (Y z j)) =
      (fun j => exitThreshold delta gamma (Y 0 j)) ∘ ShellField.translateSequence z :=
    funext fun j => congrArg (exitThreshold delta gamma) (htrans z j)
  have hm : Measurable (fun j => exitThreshold delta gamma (Y 0 j)) :=
    (measurable_exitThreshold _ _).comp (hY 0)
  rw [he, ← Measure.map_map hm ht.measurable, ht.map_eq]

private theorem exitThresholdCoefficient_pos {delta : ℝ} (hd : 0 < delta) (gamma : ℝ) :
    0 < exitThresholdCoefficient delta gamma :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos hd _)

private theorem exitThresholdCoefficient_le {delta gamma : ℝ} (hd : 0 < delta)
    (hd1 : delta ≤ 1) (hg : gamma ≤ 1 / 2) :
    exitThresholdCoefficient delta gamma ≤ 16 * delta ^ (-2 : ℝ) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_ge hd hd1
  have hp : (0 : ℝ) < 1 - gamma := by linarith only [hg]
  have h := (inv_le_comm₀ hp (by norm_num : (0 : ℝ) < 2)).2
    (show (2 : ℝ)⁻¹ ≤ 1 - gamma by linarith only [hg])
  exact neg_le_neg h

/-- Convert the depth tail into the first threshold tail using the power
of three just below the threshold level. -/
theorem measure_exitThreshold_gt_le_exp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℕ∞) {delta gamma a u : ℝ}
    (hd : 0 < delta) (hd1 : delta ≤ 1) (hg : gamma ≤ 1 / 2)
    (ha : 0 < a) (ha2 : 2 * Real.log 2 ≤ a)
    (hY : ∀ N : ℕ, 1 ≤ N → μ {j | (N : ℕ∞) < Y j} ≤
      ENNReal.ofReal (2 * Real.exp (-(a * (3 : ℝ) ^ N))))
    (hu : 3 * (16 * delta ^ (-2 : ℝ)) ≤ u) :
    μ {j | ENNReal.ofReal u < exitThreshold delta gamma (Y j)} ≤
      ENNReal.ofReal (Real.exp (-(a / (2 * (3 * (16 * delta ^ (-2 : ℝ))))) * u)) := by
  let k := exitThresholdCoefficient delta gamma
  let u0 := 3 * (16 * delta ^ (-2 : ℝ))
  have hk : 0 < k := exitThresholdCoefficient_pos hd gamma
  have hu0 : 0 < u0 := by dsimp only [u0]; positivity
  have h3 : 3 ≤ u / k := (le_div_iff₀ hk).2
    ((mul_le_mul_of_nonneg_left (exitThresholdCoefficient_le hd hd1 hg) (by norm_num)).trans hu)
  obtain ⟨N, hlo, hhi⟩ := exists_nat_pow_near ((by norm_num : (1 : ℝ) ≤ 3).trans h3)
    (by norm_num : (1 : ℝ) < 3)
  have hN : 1 ≤ N := by
    by_contra! h
    have hz : N = 0 := by omega
    rw [hz] at hhi
    exact (not_lt_of_ge h3) (by simpa using hhi)
  have hsubset : {j | ENNReal.ofReal u < exitThreshold delta gamma (Y j)} ⊆
      {j | (N : ℕ∞) < Y j} := by
    intro j hj
    change ENNReal.ofReal u < exitThreshold delta gamma (Y j) at hj
    change (N : ℕ∞) < Y j
    by_contra! hn
    have hfin : Y j ≠ ⊤ := ne_of_lt (hn.trans_lt (ENat.natCast_lt_top N))
    have hcast : ((Y j).toNat : ℕ∞) = Y j := ENat.natCast_toNat hfin
    have hn' : (Y j).toNat ≤ N := ENat.natCast_le_natCast.mp (hcast.trans_le hn)
    apply (not_lt_of_ge ?_) hj
    rw [← hcast, exitThreshold_natCast]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn') hk.le).trans
      (by simpa only [mul_comm] using (le_div_iff₀ hk).1 hlo)
  have hratio : u / u0 ≤ (3 : ℝ) ^ N := by
    apply (div_le_iff₀ hu0).2
    have h := (div_lt_iff₀ hk).1 hhi
    rw [pow_succ] at h
    refine h.le.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exitThresholdCoefficient_le hd hd1 hg) (by norm_num))
      (by positivity)
  have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  refine (measure_mono hsubset).trans ((hY N hN).trans (ENNReal.ofReal_le_ofReal ?_))
  conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hhalf := mul_le_mul_of_nonneg_left hratio (half_pos ha).le
  have habsorb := mul_le_mul_of_nonneg_left hpow (half_pos ha).le
  calc
    Real.log 2 + -(a * 3 ^ N) ≤ -(a / 2 * 3 ^ N) := by linarith only [ha2, habsorb]
    _ ≤ -(a / (2 * u0)) * u := by
      rw [show -(a / (2 * u0)) * u = -(a / 2 * (u / u0)) by ring]
      exact neg_le_neg hhalf

/-- A tail above a fixed onset gives the all-level tail, with a prefactor. -/
theorem measure_exitThreshold_gt_le_uniform {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → ℝ≥0∞) {a c u0 : ℝ}
    (hc : 0 < c) (hca : c ≤ a) (hu0 : 0 ≤ u0)
    (hS : ∀ u ≥ u0, μ {j | ENNReal.ofReal u < S j} ≤ ENNReal.ofReal (Real.exp (-a * u))) :
    ∀ u ≥ 0, μ {j | ENNReal.ofReal u < S j} ≤
      ENNReal.ofReal (Real.exp (c * u0) * Real.exp (-c * u)) := by
  intro u hu
  by_cases h : u0 ≤ u
  · apply (hS u h).trans
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hca hu
    have hp := mul_nonneg hc.le hu0
    linarith only [hmul, hp]
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hc.le]))

end SpontaneousStochasticity.Threshold
