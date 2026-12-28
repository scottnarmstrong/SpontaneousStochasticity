module

public import SpontaneousStochasticity.UniformRates.Interfaces.Averages
import SpontaneousStochasticity.UniformRates.LogMeans.Comparison
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Comparison with local means in Proposition 7.3 -/

public section

namespace SpontaneousStochasticity.UniformRates

open Homogenization MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LogMeans

private theorem ratio_lt : (1 / 2 : ℝ) ^ (3 / 8 : ℝ) < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- Telescoping the dyadic means gives the same exponent at the point. -/
private theorem telescope {d : ℕ} (v : C(closure (openCube (0 : Vec d) 3), ℝ))
    (x : closure (openCube (0 : Vec d) 3)) (A : ℝ)
    (h : ∀ u : ℝ, 0 < u → u ≤ 1 →
      |mean v x u - mean v x (u / 2)| ≤ 2 * cost d * u ^ (3 / 8 : ℝ) * A)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    |v x - mean v x r| ≤
      2 * cost d / (1 - (1 / 2 : ℝ) ^ (3 / 8 : ℝ)) * r ^ (3 / 8 : ℝ) * A := by
  let ρ (i : ℕ) := r * (1 / 2 : ℝ) ^ i
  let q := (1 / 2 : ℝ) ^ (3 / 8 : ℝ)
  have hp (i : ℕ) : 0 < ρ i := by unfold ρ; positivity
  have hu (i : ℕ) : ρ i ≤ 1 :=
    (mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hr'
  have hl : Tendsto ρ atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul r
  have he (i : ℕ) : (ρ i) ^ (3 / 8 : ℝ) = r ^ (3 / 8 : ℝ) * q ^ i := by
    unfold ρ q
    rw [Real.mul_rpow hr.le (by positivity), ← Real.rpow_natCast_mul (by norm_num),
      mul_comm (i : ℝ), Real.rpow_mul_natCast (by norm_num)]
  have step (i : ℕ) : dist (mean v x (ρ i)) (mean v x (ρ (i + 1))) ≤
      2 * cost d * r ^ (3 / 8 : ℝ) * A * q ^ i := by
    have hs : ρ (i + 1) = ρ i / 2 := by unfold ρ; rw [pow_succ]; ring
    rw [Real.dist_eq, hs]
    refine (h _ (hp i) (hu i)).trans_eq ?_
    rw [he]
    ring
  have ht := dist_le_of_le_geometric_of_tendsto₀ q _ ratio_lt step
    (tendsto_mean v x hp hu hl)
  rw [dist_comm, Real.dist_eq, show ρ 0 = r by simp [ρ]] at ht
  exact ht.trans_eq (by unfold q; ring)

end LogMeans

open LogMeans

/-- Proposition 7.3, Steps 1–2. The log-time norm controls the error of
clipped spatial averaging at every viscosity of the dyadic interval,
for both signs and uniformly over the unit ball of bounded loads. -/
theorem logMeans (hm : supremaMeasurableStmt) : logMeansStmt := by
  intro d inst hd
  let C := 2 * cost d / (1 - (1 / 2 : ℝ) ^ (3 / 8 : ℝ))
  have hC : 0 < C := div_pos (mul_pos zero_lt_two cost_pos) (sub_pos.mpr ratio_lt)
  refine ⟨C, hC, ?_⟩
  intro γ hg a _ j b s hs r hr hr' Q f x W v m
  have hp : 0 < C * r ^ (3 / 8 : ℝ) := by positivity
  by_cases hA : logAverage hd hg a j.1 = ⊤
  · rw [hA, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
    exact le_top
  have h := telescope v x (logAverage hd hg a j.1).toReal
    (fun _ hu hu' => nested hm hd hg a j b f x hA hs hu hu') hr hr'
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_toReal hA]

end SpontaneousStochasticity.UniformRates
