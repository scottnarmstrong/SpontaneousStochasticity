module

public import SpontaneousStochasticity.Endpoint.WeightedSum
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # The passage from finite piece estimates to the endpoint sum -/

public section

namespace SpontaneousStochasticity.Endpoint

open Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Pointwise limits inherit the uniform L² bounds on partial sums. -/
theorem eLpNorm_le_of_tendsto_partial_sum
    (F : ℕ → X → ℂ) (f : X → ℂ) (hF : ∀ l, Measurable (F l))
    (hf : ∀ x, Tendsto (fun N : ℕ => ∑ l ∈ Finset.range N, F l x) atTop (𝓝 (f x)))
    (K : ℝ) (a : ℕ → ℝ) (hK : 0 ≤ K) (ha : ∀ l, 0 ≤ a l) (haSum : Summable a)
    (hbound : ∀ l, eLpNorm (F l) 2 μ ≤ ENNReal.ofReal (K * a l)) :
    MemLp f 2 μ ∧ eLpNorm f 2 μ ≤ ENNReal.ofReal (K * ∑' l, a l) := by
  let G (N : ℕ) : X → ℂ := ∑ l ∈ Finset.range N, F l
  have hG (N : ℕ) : Measurable (G N) := by
    rw [show G N = (fun x => ∑ l ∈ Finset.range N, F l x) from funext (fun x => Finset.sum_apply x _ _)]
    exact Finset.measurable_sum _ fun l _ => hF l
  have hG' (x : X) : Tendsto (fun n => G n x) atTop (𝓝 (f x)) := by
    simpa only [G, Finset.sum_apply] using hf x
  have hf' : Measurable f := measurable_of_tendsto_metrizable hG (tendsto_pi_nhds.mpr hG')
  have hN (N : ℕ) : eLpNorm (G N) 2 μ ≤ ENNReal.ofReal (K * ∑' l, a l) := by
    refine (eLpNorm_sum_le (by norm_num)).trans ((Finset.sum_le_sum fun l _ => hbound l).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg hK (ha l)), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (haSum.sum_le_tsum _ (fun l _ => ha l)) hK)
  have he := (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hG n).aestronglyMeasurable) f
    hf'.aestronglyMeasurable (ae_of_all _ hG')).trans
    (liminf_le_of_frequently_le' (Filter.Frequently.of_forall hN))
  exact ⟨he.trans_lt ENNReal.ofReal_lt_top, he⟩

/-- After weighting the commutator by the smoothed derivative, the powers
`2^(±γ n/2)` cancel and the discrete square bounds give harmonic summability. -/
theorem summable_endpoint_commutator_product {gamma : ℝ} (hγ : 0 < gamma)
    (a c N : ℕ → ℝ) (A : ℝ) (_hA : 0 ≤ A) (ha : ∀ n, 0 ≤ a n)
    (hc : ∀ n, 0 ≤ c n) (hN : ∀ n, 0 ≤ N n)
    (hsa : Summable (fun n => a n ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ))))
    (hsc : Summable (fun n => c n ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ))))
    (hbound : ∀ n, N n ≤ A * (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) *
      Real.sqrt (1 + (n : ℝ)) * ∑' l, endpointKernel gamma (endpointLag n l) * a l) :
    Summable (fun n => N n * ((2 : ℝ) ^ (gamma * (n : ℝ) / 2) * c n) / (1 + (n : ℝ))) := by
  let b := fun n : ℕ => ∑' l, endpointKernel gamma (endpointLag n l) * a l
  have hb (n : ℕ) : 0 ≤ b n := tsum_nonneg fun l =>
    mul_nonneg (by unfold endpointKernel; positivity) (ha l)
  have hsb := (summable_endpoint_weighted_convolution hγ a ha hsa).2
  have hp := (summable_endpoint_weighted_product b c hb hc hsb hsc).mul_left A
  apply Summable.of_nonneg_of_le (fun n => div_nonneg (mul_nonneg (hN n) (mul_nonneg (by positivity) (hc n))) (by positivity)) (fun n => ?_) hp
  let L := 1 + (n : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  change _ ≤ A * (b n * c n / Real.sqrt L)
  calc
    _ ≤ (A * (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * Real.sqrt L * b n) *
        ((2 : ℝ) ^ (gamma * (n : ℝ) / 2) * c n) / L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound n) (mul_nonneg (by positivity) (hc n))) hL.le
    _ = _ := by
      have hh : (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * (2 : ℝ) ^ (gamma * (n : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show -gamma * (n : ℝ) / 2 + gamma * (n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      have hroot : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
      have hdiv : Real.sqrt L / L = (Real.sqrt L)⁻¹ := by
        calc
          _ = Real.sqrt L / (Real.sqrt L * Real.sqrt L) := by rw [hroot]
          _ = _ := by field_simp [Real.sqrt_ne_zero'.mpr hL]
      calc
        _ = A * (b n * c n) * (Real.sqrt L / L) *
            ((2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * (2 : ℝ) ^ (gamma * (n : ℝ) / 2)) := by ring
        _ = _ := by rw [hh, mul_one, hdiv, div_eq_mul_inv, mul_assoc]

end SpontaneousStochasticity.Endpoint
