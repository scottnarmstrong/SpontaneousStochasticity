module

import SpontaneousStochasticity.BlockExpansion.FluxTest.Estimate
public import SpontaneousStochasticity.BlockExpansion.FluxTest.Approximation
import SpontaneousStochasticity.BlockExpansion.FluxTest.Joint

/-! # Cutoff averages and the tail of an integrable stationary sum -/

public section

namespace SpontaneousStochasticity.BlockExpansion.FluxTest

open MeasureTheory Homogenization Filter Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace Topology Pointwise NNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

local notation "Q" => openCube (0 : Vec d) 1
local notation "ν₀" => volumeMeasureOn (openCube (0 : Vec d) 1)
local instance : IsProbabilityMeasure ν₀ := unit_prob

@[expose] noncomputable def avg (χ : Vec d → ℝ) (R : ℝ) (f : ShellSequence d → ℝ)
    (ω : ShellSequence d) := ∫ x, χ x * f (shiftR R (ω,x)) ∂ν₀

private theorem weighted_integrable (hP : ShellLaw d γ cstar P)
    {χ : Vec d → ℝ} (hχ : MemLp χ ∞ ν₀)
    {f : ShellSequence d → ℝ} (hf : Integrable f P.toMeasure) (R : ℝ) :
    Integrable (fun t : ShellSequence d × Vec d => χ t.2 * f (shiftR R t))
      (P.toMeasure.prod ν₀) :=
  (((preserves hP R).integrable_comp hf.aestronglyMeasurable).2 hf).mul_of_top_right
    (hχ.comp_measurePreserving measurePreserving_snd)

/-- A unit-mass weighted average of an integrable observable preserves its expectation. -/
theorem avg_law (hP : ShellLaw d γ cstar P)
    {χ : Vec d → ℝ} (hχ : MemLp χ ∞ ν₀) (h1 : (∫ x, χ x ∂ν₀) = 1)
    {f : ShellSequence d → ℝ} (hf : Integrable f P.toMeasure) (R : ℝ) :
    Integrable (avg χ R f) P.toMeasure ∧
      (∫ ω, avg χ R f ω ∂P.toMeasure) = ∫ ω, f ω ∂P.toMeasure := by
  have hi := weighted_integrable hP hχ hf R
  refine ⟨hi.integral_prod_left, ?_⟩
  have he (x : Vec d) : (∫ ω, f (shiftR R (ω,x)) ∂P.toMeasure) = ∫ ω, f ω ∂P.toMeasure := by
    have hm := Ergodic.shellLaw_measurePreserving_translate hP (R • x)
    exact (integral_map hm.measurable.aemeasurable (f := f)
      (by rw [hm.map_eq]; exact hf.aestronglyMeasurable)).symm.trans (by rw [hm.map_eq])
  unfold avg
  rw [integral_integral_swap hi]
  simp_rw [integral_const_mul, he]
  rw [integral_mul_const, h1, one_mul]

@[expose] noncomputable def tail {Ω : Type*} (f : Ω → ℝ) (n : ℕ) (ω : Ω) :=
  max (|f ω| - n) 0

theorem tail_integrable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    [IsFiniteMeasure m] {f : Ω → ℝ} (hf : Integrable f m) (n : ℕ) :
    Integrable (tail f n) m :=
  (hf.abs.sub (integrable_const (n : ℝ))).pos_part

theorem tail_limit {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    [IsFiniteMeasure m] {f : Ω → ℝ} (hf : Integrable f m) :
    Tendsto (fun n => ∫ ω, tail f n ω ∂m) atTop (𝓝 0) := by
  have hlim (ω : Ω) : Tendsto (fun n => tail f n ω) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f ω|)]
      with n hn
    exact (max_eq_right (sub_nonpos.mpr hn)).symm
  have hb (n : ℕ) (ω : Ω) : ‖tail f n ω‖ ≤ |f ω| := by
    rw [tail, Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (Nat.cast_nonneg _)) (abs_nonneg _)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F := tail f) (f := fun _ => 0) (fun ω => |f ω|)
    (fun n => (tail_integrable hf n).aestronglyMeasurable) hf.abs
    (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hlim)

/-- The tail is taken on the entire observable before any spatial averaging. -/
theorem avg_truncated (hP : ShellLaw d γ cstar P)
    {χ : Vec d → ℝ} (hχ : MemLp χ ∞ ν₀) (h0 : ∀ x, 0 ≤ χ x)
    (h1 : (∫ x, χ x ∂ν₀) = 1)
    {f : ShellSequence d → ℝ} (hf : Integrable f P.toMeasure) (n : ℕ) (R : ℝ) :
    ∀ᵐ ω ∂P.toMeasure, 0 ≤ avg χ R (tail f n) ω ∧
      |avg χ R f ω| ≤ n + avg χ R (tail f n) ω := by
  filter_upwards [(weighted_integrable hP hχ hf R).prod_right_ae,
    (weighted_integrable hP hχ (tail_integrable hf n) R).prod_right_ae] with ω hi ht
  refine ⟨integral_nonneg (fun x => mul_nonneg (h0 x) (le_max_right _ _)), ?_⟩
  calc
    _ ≤ ∫ x, |χ x * f (shiftR R (ω,x))| ∂ν₀ := abs_integral_le_integral_abs
    _ ≤ ∫ x, χ x * n + χ x * tail f n (shiftR R (ω,x)) ∂ν₀ := by
      refine integral_mono hi.abs (((hχ.integrable le_top).mul_const (n : ℝ)).add ht) ?_
      intro x
      dsimp only
      rw [abs_mul, abs_of_nonneg (h0 x), ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (h0 x)
      rw [add_comm]
      exact sub_le_iff_le_add.mp (le_max_left _ _)
    _ = _ := by
      rw [integral_add ((hχ.integrable le_top).mul_const (n : ℝ)) ht,
        integral_mul_const, h1, one_mul]
      rfl

end SpontaneousStochasticity.BlockExpansion.FluxTest
