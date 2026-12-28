module

public import SpontaneousStochasticity.BlockExpansion.FluxTest.Averages
import SpontaneousStochasticity.BlockExpansion.FluxTest.Joint

/-! # Passing to the mean under a spatial product bound -/

public section

namespace SpontaneousStochasticity.BlockExpansion.FluxTest

open MeasureTheory Homogenization Filter Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace Topology Pointwise NNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

local notation "Q" => openCube (0 : Vec d) 1
local notation "ν₀" => volumeMeasureOn (openCube (0 : Vec d) 1)
local instance : IsProbabilityMeasure ν₀ := unit_prob

variable {N : ℕ}

private theorem split_bound {a t δ : ℝ} {n : ℕ} (ht : 0 ≤ t) (ha : |a| ≤ n + t)
    {x y : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) (h : |a| ≤ ∑ i, x i * y i) (hδ : 0 < δ) :
    |a| ≤ t + δ * (∑ i, x i) + (n / δ ^ 2) * ∑ i, y i ^ 2 := by
  have hs : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hy : ∀ i, y i ≤ δ
  · have H : |a| ≤ (∑ i, x i) * δ := by
      rw [Finset.sum_mul]
      exact h.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy i) (hx i))
    rw [mul_comm δ]
    exact H.trans ((le_add_of_nonneg_left ht).trans (le_add_of_nonneg_right (by positivity)))
  push Not at hy
  obtain ⟨i, hi⟩ := hy
  have he : δ ^ 2 ≤ ∑ j, y j ^ 2 :=
    (pow_le_pow_left₀ hδ.le hi.le 2).trans
      (Finset.single_le_sum (f := fun j => y j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hn : (n : ℝ) ≤ n / δ ^ 2 * ∑ j, y j ^ 2 := by
    calc
      _ = n / δ ^ 2 * δ ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hpos := mul_nonneg hδ.le (Finset.sum_nonneg (s := Finset.univ) fun j _ => hx j)
  linarith only [ha, hn, hpos]

private theorem mean_bound {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {a t : Ω → ℝ} (ha : Integrable a m) (ht : Integrable t m)
    {n : ℕ} (htr : ∀ᵐ ω ∂m, 0 ≤ t ω ∧ |a ω| ≤ n + t ω)
    {X Y : Fin N → Ω → ℝ} (hx : ∀ i, Integrable (X i) m)
    (hy : ∀ i, Integrable (fun ω => Y i ω ^ 2) m)
    (hx0 : ∀ i ω, 0 ≤ X i ω)
    (hb : ∀ᵐ ω ∂m, |a ω| ≤ ∑ i, X i ω * Y i ω) {δ : ℝ} (hδ : 0 < δ) :
    |∫ ω, a ω ∂m| ≤ (∫ ω, t ω ∂m) + δ * (∑ i, ∫ ω, X i ω ∂m) +
      (n / δ ^ 2) * ∑ i, ∫ ω, Y i ω ^ 2 ∂m := by
  have hX := integrable_finsetSum Finset.univ (fun i _ => hx i)
  have hY := integrable_finsetSum Finset.univ (fun i _ => hy i)
  refine abs_integral_le_integral_abs.trans ?_
  have hi := (ht.add (hX.const_mul δ)).add (hY.const_mul (n / δ ^ 2))
  refine (integral_mono_ae ha.abs hi ?_).trans ?_
  · filter_upwards [htr, hb] with ω hw h
    exact split_bound (x := fun i => X i ω) (y := fun i => Y i ω) hw.1 hw.2
      (fun i => hx0 i ω) h hδ
  · rw [integral_add' (ht.add (hX.const_mul δ)) (hY.const_mul (n / δ ^ 2)),
      integral_add' ht (hX.const_mul δ), integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun i _ => hx i), integral_finsetSum _ (fun i _ => hy i)]

/-- Two thresholds suffice. The large-potential event costs its second moment
times the truncation level, and the large-observable tail is uniform in the radius. -/
theorem mean_zero (hP : ShellLaw d γ cstar P)
    {χ : Vec d → ℝ} (hχ : MemLp χ ∞ ν₀) (h0 : ∀ x, 0 ≤ χ x)
    (h1 : (∫ x, χ x ∂ν₀) = 1)
    {f : ShellSequence d → ℝ} (hf : Integrable f P.toMeasure)
    {X Y : Fin N → ℝ → ShellSequence d → ℝ} {M : Fin N → ℝ}
    (hx : ∀ i R, Integrable (X i R) P.toMeasure ∧
      (∫ ω, X i R ω ∂P.toMeasure) = M i)
    (hx0 : ∀ i R ω, 0 ≤ X i R ω)
    (hy : ∀ i R, 0 < R → Integrable (fun ω => Y i R ω ^ 2) P.toMeasure)
    (hl : ∀ i, Tendsto (fun R => ∫ ω, Y i R ω ^ 2 ∂P.toMeasure) atTop (𝓝 0))
    (hb : ∀ R, 0 < R → ∀ᵐ ω ∂P.toMeasure,
      |avg χ R f ω| ≤ ∑ i, X i R ω * Y i R ω) :
    (∫ ω, f ω ∂P.toMeasure) = 0 := by
  have hsum : Tendsto (fun R => ∑ i, ∫ ω, Y i R ω ^ 2 ∂P.toMeasure) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hl i)
  have he (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      |∫ ω, f ω ∂P.toMeasure| ≤ (∫ ω, tail f n ω ∂P.toMeasure) + δ * ∑ i, M i := by
    have H := (hsum.const_mul (n / δ ^ 2)).const_add
      ((∫ ω, tail f n ω ∂P.toMeasure) + δ * ∑ i, M i)
    rw [mul_zero, add_zero] at H
    apply ge_of_tendsto H
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    obtain ⟨ha, ha'⟩ := avg_law hP hχ h1 hf R
    obtain ⟨ht, ht'⟩ := avg_law hP hχ h1 (tail_integrable hf n) R
    have hh := mean_bound (X := fun i => X i R) (Y := fun i => Y i R)
      ha ht (avg_truncated hP hχ h0 h1 hf n R) (fun i => (hx i R).1)
      (fun i => hy i R hR) (fun i => hx0 i R) (hb R hR) hδ
    simpa only [ha', ht', fun i => (hx i R).2] using hh
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto (tail_limit hf)
  refine Eventually.of_forall fun n => ?_
  have hlim := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (∑ i, M i)).const_add
    (∫ ω, tail f n ω ∂P.toMeasure)
  rw [zero_mul, add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact he n _ (inv_pos.mpr hr)

end SpontaneousStochasticity.BlockExpansion.FluxTest
