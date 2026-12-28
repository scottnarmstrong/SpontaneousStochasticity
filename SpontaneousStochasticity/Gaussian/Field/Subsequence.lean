module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-! # A common almost-sure subsequence for countably many spatial restrictions -/

public section

namespace SpontaneousStochasticity.Gaussian

open Filter MeasureTheory
open scoped ENNReal Topology

/-- The finite set of indices whose fixed natural-number codes are below the cutoff. -/
noncomputable def gaussianCountablePrefix (I : Type*) [Countable I] (n : ℕ) : Finset I :=
  let enc := Encodable.ofCountable I
  (Finset.range n).preimage (@Encodable.encode I enc)
    (@Encodable.encode_injective I enc).injOn

theorem tendsto_gaussianCountablePrefix (I : Type*) [Countable I] :
    Tendsto (gaussianCountablePrefix I) atTop atTop := by
  exact (tendsto_finset_preimage_atTop_atTop
    (@Encodable.encode_injective I (Encodable.ofCountable I))).comp tendsto_finset_range

private def gaussianStrictCutoff (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => b 0
  | n + 1 => max (b (n + 1)) (gaussianStrictCutoff b n + 1)

private theorem le_gaussianStrictCutoff (b : ℕ → ℕ) (n : ℕ) :
    b n ≤ gaussianStrictCutoff b n := by
  cases n
  · exact le_rfl
  · exact le_max_left _ _

private theorem strictMono_gaussianStrictCutoff (b : ℕ → ℕ) :
    StrictMono (gaussianStrictCutoff b) :=
  strictMono_nat_of_lt_succ fun _ => (Nat.lt_succ_self _).trans_le (le_max_right _ _)

/-- Convergence in measure in each of countably many spaces admits one strictly increasing
subsequence with simultaneous almost-sure convergence. -/
theorem exists_gaussianSubsequence {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {E : I → Type*} [(i : I) → EMetricSpace (E i)] {μ : Measure Ω}
    {X : (i : I) → ℕ → Ω → E i} {Y : (i : I) → Ω → E i}
    (hX : ∀ i, TendstoInMeasure μ (X i) atTop (Y i)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => X i (N n) ω) atTop (𝓝 (Y i ω)) := by
  classical
  let b := fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ n
  let error := fun i n m => {ω | b n ≤ edist (X i m ω) (Y i ω)}
  have hcut (n : ℕ) : ∃ cutoff : ℕ, ∀ m ≥ cutoff, ∀ i ∈ gaussianCountablePrefix I n,
      μ (error i n m) ≤ b n := by
    refine eventually_atTop.1 ((gaussianCountablePrefix I n).eventually_all.2 ?_)
    intro i _
    exact eventually_atTop.2 (ExistsSeqTendstoAe.exists_nat_measure_lt_two_inv (hX i) n)
  choose cutoff hcutoff using hcut
  let N := gaussianStrictCutoff cutoff
  refine ⟨N, strictMono_gaussianStrictCutoff cutoff, ae_all_iff.2 fun i => ?_⟩
  let bad := fun n => if i ∈ gaussianCountablePrefix I n then error i n (N n) else ∅
  have hbad (n : ℕ) : μ (bad n) ≤ b n := by
    by_cases h : i ∈ gaussianCountablePrefix I n
    · simpa only [bad, ite_eq_left h] using
        hcutoff n (N n) (le_gaussianStrictCutoff cutoff n) i h
    · simp [bad, h, zero_le]
  have hs : (∑' n, μ (bad n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
    simp [b, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
  have hmem : ∀ᶠ n in atTop, i ∈ gaussianCountablePrefix I n :=
    (tendsto_gaussianCountablePrefix I).eventually (eventually_finset_mem_atTop i)
  have hb : Tendsto b atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  filter_upwards [ae_eventually_notMem hs] with ω hω
  refine EMetric.tendsto_atTop.2 fun ε hε => eventually_atTop.1 ?_
  filter_upwards [hmem, hω, hb.eventually (gt_mem_nhds hε)] with n hi hn hbε
  have herr : ¬b n ≤ edist (X i (N n) ω) (Y i ω) := by
    simpa only [bad, ite_eq_left hi, error, Set.mem_ofPred_eq] using hn
  exact (lt_of_not_ge herr).trans hbε

end SpontaneousStochasticity.Gaussian
