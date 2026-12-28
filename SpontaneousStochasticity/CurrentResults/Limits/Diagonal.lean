module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import SpontaneousStochasticity.CurrentResults.Limits.Maximizing
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Simultaneous approximation of the image and the quadratic value -/

public section

namespace SpontaneousStochasticity.CurrentResults.Limits

open Filter
open scoped ENNReal Topology

/-- Select a column in each row of a converging array. The largest eligible
column tends to infinity, and the initial rows may use column zero. -/
private theorem diagonal {X : Type*} [PseudoMetricSpace X]
    (x : ℕ → ℕ → X) (y : ℕ → X) (p : X)
    (hx : ∀ k, Tendsto (fun n => x n k) atTop (𝓝 (y k)))
    (hy : Tendsto y atTop (𝓝 p)) :
    ∃ k : ℕ → ℕ, Tendsto (fun n => x n (k n)) atTop (𝓝 p) := by
  let ε (k : ℕ) := 1 / ((k : ℝ) + 1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose N hN using fun k => eventually_atTop.1
    (Metric.tendsto_nhds.1 (hx k) (ε k) (by unfold ε; positivity))
  let k (n : ℕ) := Nat.findGreatest (fun j => N j ≤ n) n
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop j, eventually_ge_atTop (N j)] with n hj hn
    exact Nat.le_findGreatest hj hn
  refine ⟨k, (hy.comp hk).congr_dist ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (he.comp hk)
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  have hkn : N (k n) ≤ n := Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) hn
  rw [dist_comm]
  exact (hN (k n) n hkn).le

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Evaluation at a fixed vector preserves operator norm convergence. -/
theorem tendsto_apply {ι : Type*} {l : Filter ι} {T : ι → H →L[ℝ] H} {R : H →L[ℝ] H}
    (ht : Tendsto T l (𝓝 R)) (h : H) :
    Tendsto (fun i => T i h) l (𝓝 (R h)) :=
  ((ContinuousLinearMap.apply ℝ H h).continuous.tendsto R).comp ht

/-- Proposition 10.5, Step 2. Choose the directions along the entire
prescribed operator sequence, controlling both coordinates at once. -/
theorem diagonal_directions {D : H →L[ℝ] H} {q : H} {a : ℝ} (ha : 0 < a)
    (hsym : ∀ x y, inner ℝ x (D y) = inner ℝ (D x) y)
    (hD : ∀ x, 0 ≤ inner ℝ x (D x) ∧ inner ℝ x (D x) ≤ a⁻¹ * ‖x‖ ^ 2)
    {A : ℕ → H →L[ℝ] H} (hA : Tendsto A atTop (𝓝 D))
    {S : ℝ≥0∞} (hS : S = ⨆ x, ENNReal.ofReal (2 * inner ℝ q x - inner ℝ x (D x)))
    (hfin : S < ⊤) :
    ∃ h : ℕ → H, Tendsto (fun n => A n (h n)) atTop (𝓝 q) ∧
      Tendsto (fun n => ENNReal.ofReal (inner ℝ (h n) (A n (h n)))) atTop (𝓝 S) := by
  obtain ⟨g, hg, hv⟩ := maximizing_sequence ha hsym hD hS hfin
  let x (n k : ℕ) := (A n (g k), inner ℝ (g k) (A n (g k)))
  let y (k : ℕ) := (D (g k), inner ℝ (g k) (D (g k)))
  have hx (k : ℕ) : Tendsto (fun n => x n k) atTop (𝓝 (y k)) :=
    (tendsto_apply hA (g k)).prodMk_nhds (tendsto_const_nhds.inner (tendsto_apply hA (g k)))
  obtain ⟨k, hk⟩ := diagonal x y (q, S.toReal) hx (hg.prodMk_nhds hv)
  refine ⟨g ∘ k, hk.fst_nhds, ?_⟩
  have ht := ENNReal.tendsto_ofReal hk.snd_nhds
  rw [ENNReal.ofReal_toReal hfin.ne] at ht
  exact ht

end SpontaneousStochasticity.CurrentResults.Limits
