module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Simultaneous sublinearity along deterministic scales -/

public section

namespace SpontaneousStochasticity.Deductions.Slopes

open Filter MeasureTheory
open scoped ENNReal Topology

/-- A finite family of vanishing second moments has a common increasing
subsequence on which the squared sizes are summable almost surely. -/
theorem exists_ae_summable_subsequence {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (f : ι → ℕ → Ω → ℝ≥0∞)
    (hmeas : ∀ i n, AEMeasurable (f i n) μ)
    (hmean : ∀ i, Tendsto (fun n => ∫⁻ ω, (f i n ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      ∀ᵐ ω ∂μ, ∀ i, ∑' j, (f i (N j) ω) ^ 2 ≠ ∞ := by
  classical
  let m (n : ℕ) := ∑ i, ∫⁻ ω, (f i n ω) ^ 2 ∂μ
  have hm : Tendsto m atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (s := Finset.univ) fun i _ => hmean i)
  have hthreshold (j : ℕ) : ∃ K : ℕ, ∀ n ≥ K, m n ≤ (2⁻¹ : ℝ≥0∞) ^ j :=
    eventually_atTop.1 (hm.eventually_le_const (pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))))
  choose K hK using hthreshold
  let N : ℕ → ℕ := Nat.rec (K 0) (fun j n => max (K (j + 1)) (n + 1))
  have hN (j : ℕ) : K j ≤ N j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_left _ _
  refine ⟨N, strictMono_nat_of_lt_succ fun j => (Nat.lt_succ_self _).trans_le (le_max_right _ _), ?_⟩
  have hsum (i : ι) : (∫⁻ ω, ∑' j, (f i (N j) ω) ^ 2 ∂μ) < ∞ := by
    rw [lintegral_tsum fun j => (hmeas i (N j)).pow_const 2]
    calc
      _ ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j := ENNReal.tsum_le_tsum fun j =>
        (Finset.single_le_sum (f := fun i => ∫⁻ ω, (f i (N j) ω) ^ 2 ∂μ)
          (fun _ _ => bot_le) (Finset.mem_univ i)).trans (hK j (N j) (hN j))
      _ < ∞ := by rw [ENNReal.tsum_geometric_two]; norm_num
  exact ae_all_iff.2 fun i =>
    ae_lt_top' (AEMeasurable.tsum fun j => (hmeas i (N j)).pow_const 2) (hsum i).ne |>.mono
      fun _ h => h.ne

/-- A summable sequence of squared sizes converges to zero in size. -/
theorem tendsto_zero_of_summable_squares {f : ℕ → ℝ≥0∞}
    (h : ∑' j, f j ^ 2 ≠ ∞) : Tendsto f atTop (𝓝 0) := by
  have hsq := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h
  apply ENNReal.tendsto_atTop_zero.2
  intro ε hε
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 hsq (ε ^ 2)
    (pos_iff_ne_zero.mpr (pow_ne_zero _ hε.ne'))
  refine ⟨N, fun n hn => ?_⟩
  have hb := hN n hn
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast] at hb
  exact (ENNReal.rpow_le_rpow_iff (by norm_num)).mp hb

/-- A common sequence of quotient indices meets the progression starting
at any finite depth, after discarding its initial indices. -/
theorem progression_subsequence {N : ℕ → ℕ} (hN : StrictMono N) (b : ℕ)
    (X : ℕ) :
    ∃ M : ℕ → ℕ, Tendsto M atTop atTop ∧
      ∀ᶠ j in atTop, X + b * M j = b * N j + X % b := by
  let M (j : ℕ) := N j - X / b
  have ht := hN.tendsto_atTop
  refine ⟨M, tendsto_atTop.2 fun k => ?_, ?_⟩
  · filter_upwards [tendsto_atTop.1 ht (k + X / b)] with j hj
    dsimp only [M]
    omega
  · filter_upwards [tendsto_atTop.1 ht (X / b)] with j hj
    have he := Nat.mod_add_div X b
    change X + b * (N j - X / b) = b * N j + X % b
    rw [Nat.mul_sub_left_distrib, ← Nat.add_sub_assoc (Nat.mul_le_mul_left b hj)]
    omega

end SpontaneousStochasticity.Deductions.Slopes
