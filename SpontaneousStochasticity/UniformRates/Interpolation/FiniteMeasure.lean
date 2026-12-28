module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Interpolation for an adjoint pair on a finite measure space

The matrix of pairings between indicators of two partitions has absolute
row and column sums controlled by the measures of the corresponding sets.
Weighted Cauchy–Schwarz then gives the L² bound for simple functions.
-/

noncomputable section

namespace SpontaneousStochasticity.UniformRates.Interpolation

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

private def cell (μ : Measure α) [IsFiniteMeasure μ] (p : SimpleFunc α ℝ) (i : ℝ) : Lp ℝ 2 μ :=
  indicatorConstLp 2 (p.measurableSet_fiber i) (measure_ne_top μ _) 1

private theorem sum_cell_ae (p : SimpleFunc α ℝ) (c : ℝ → ℝ) :
    ⇑(∑ i ∈ p.range, c i • cell μ p i) =ᵐ[μ] fun x => c (p x) := by
  classical
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (i : ℝ) : ⇑(c i • cell μ p i) =ᵐ[μ]
      (p ⁻¹' {i}).indicator (fun _ => c i) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    have he : ⇑(cell μ p i) =ᵐ[μ] (p ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) :=
      indicatorConstLp_coeFn
    filter_upwards [he] with x hx
    change c i * cell μ p i x = _
    rw [hx]
    by_cases hi : p x = i <;> simp [Set.indicator, hi]
  refine (eventuallyEq_sum fun i _ => h i).trans (.of_forall fun x => ?_)
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (p x) (p.mem_range_self x)]
  · simp
  · intro j _ hj
    exact Set.indicator_of_notMem (by simpa using Ne.symm hj) _

private theorem expand (f : Lp ℝ 2 μ) (p : SimpleFunc α ℝ) (hp : f =ᵐ[μ] p) :
    f = ∑ i ∈ p.range, i • cell μ p i :=
  Lp.ext (hp.trans (sum_cell_ae p id).symm)

private theorem fiber_energy (f : Lp ℝ 2 μ) (p : SimpleFunc α ℝ) (hp : f =ᵐ[μ] p) :
    ∑ i ∈ p.range, i ^ 2 * μ.real (p ⁻¹' {i}) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => lhs; rw [expand f p hp]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, cell, L2.inner_indicatorConstLp_one]
  have hi : f =ᵐ[μ.restrict (p ⁻¹' {i})] fun _ => i := by
    filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem (p.measurableSet_fiber i)]
      with x hx hxi
    exact hx.trans hxi
  rw [integral_congr_ae hi, setIntegral_const, smul_eq_mul]
  ring

private theorem row_bound (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) {K : ℝ}
    (hT : ∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, ‖f x‖ ≤ 1) → ∀ᵐ x ∂μ, ‖T f x‖ ≤ K)
    (p q : SimpleFunc α ℝ) (i : ℝ) :
    ∑ j ∈ q.range, |⟪cell μ p i, T (cell μ q j)⟫_ℝ| ≤ K * μ.real (p ⁻¹' {i}) := by
  let m (j : ℝ) := ⟪cell μ p i, T (cell μ q j)⟫_ℝ
  let c (j : ℝ) : ℝ := if 0 ≤ m j then 1 else -1
  let f := ∑ j ∈ q.range, c j • cell μ q j
  have hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1 := by
    filter_upwards [sum_cell_ae (μ := μ) q c] with x hx
    rw [show f x = c (q x) from hx]
    unfold c
    split <;> simp
  have he : ∑ j ∈ q.range, |m j| = ⟪cell μ p i, T f⟫_ℝ := by
    simp only [f, map_sum, map_smul, inner_sum, real_inner_smul_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    change |m j| = c j * m j
    by_cases hj : 0 ≤ m j
    · simp [c, hj, abs_of_nonneg hj]
    · simp [c, hj, abs_of_neg (not_le.mp hj)]
  change ∑ j ∈ q.range, |m j| ≤ _
  rw [he, cell, L2.inner_indicatorConstLp_one]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ _) (ae_restrict_of_ae (hT f hf))

private theorem row_energy (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) {K : ℝ}
    (hT : ∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, ‖f x‖ ≤ 1) → ∀ᵐ x ∂μ, ‖T f x‖ ≤ K)
    (f : Lp ℝ 2 μ) (p q : SimpleFunc α ℝ) (hp : f =ᵐ[μ] p) :
    ∑ i ∈ p.range, ∑ j ∈ q.range, i ^ 2 * |⟪cell μ p i, T (cell μ q j)⟫_ℝ| ≤
      K * ‖f‖ ^ 2 := by
  rw [← fiber_energy f p hp, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (row_bound T hT p q i) (sq_nonneg _)

private theorem weighted_cauchy (s t : Finset ℝ) (m : ℝ → ℝ → ℝ) {A B : ℝ}
    (hr : ∑ i ∈ s, ∑ j ∈ t, i ^ 2 * |m i j| ≤ A)
    (hc : ∑ j ∈ t, ∑ i ∈ s, j ^ 2 * |m i j| ≤ B) :
    (∑ i ∈ s, ∑ j ∈ t, i * (j * m i j)) ^ 2 ≤ A * B := by
  let a (z : ℝ × ℝ) := z.1 ^ 2 * |m z.1 z.2|
  let b (z : ℝ × ℝ) := z.2 ^ 2 * |m z.1 z.2|
  let r (z : ℝ × ℝ) := z.1 * (z.2 * m z.1 z.2)
  have ha (z : ℝ × ℝ) : 0 ≤ a z := mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hb (z : ℝ × ℝ) : 0 ≤ b z := mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have he (z : ℝ × ℝ) : r z ^ 2 ≤ a z * b z := by
    unfold r a b
    rw [mul_mul_mul_comm, ← sq, sq_abs, mul_pow, mul_pow, mul_assoc]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s ×ˢ t)
    (fun z _ => ha z) (fun z _ => hb z) (fun z _ => he z)
  have hb' : 0 ≤ ∑ z ∈ s ×ˢ t, b z := Finset.sum_nonneg fun z _ => hb z
  have ha' : ∑ z ∈ s ×ˢ t, a z ≤ A := by rw [Finset.sum_product]; exact hr
  have hc' : ∑ z ∈ s ×ˢ t, b z ≤ B := by rw [Finset.sum_product_right]; exact hc
  rw [Finset.sum_product s t r] at h
  exact h.trans (mul_le_mul ha' hc' hb' ((Finset.sum_nonneg fun z _ => ha z).trans ha'))

variable (T S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) {K : ℝ} (hK : 0 ≤ K)
    (hadj : ∀ f g, ⟪T f, g⟫_ℝ = ⟪f, S g⟫_ℝ)
    (hT : ∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, ‖f x‖ ≤ 1) → ∀ᵐ x ∂μ, ‖T f x‖ ≤ K)
    (hS : ∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, ‖f x‖ ≤ 1) → ∀ᵐ x ∂μ, ‖S f x‖ ≤ K)

include hK hadj hT hS in
private theorem simple_bound (f g : Lp ℝ 2 μ) (p q : SimpleFunc α ℝ)
    (hp : f =ᵐ[μ] p) (hq : g =ᵐ[μ] q) :
    ⟪f, T g⟫_ℝ ≤ ‖f‖ * (K * ‖g‖) := by
  let m (i j : ℝ) := ⟪cell μ p i, T (cell μ q j)⟫_ℝ
  have hm (i j : ℝ) : m i j = ⟪cell μ q j, S (cell μ p i)⟫_ℝ :=
    (real_inner_comm _ _).trans (hadj _ _)
  have hc : ∑ j ∈ q.range, ∑ i ∈ p.range, j ^ 2 * |m i j| ≤ K * ‖g‖ ^ 2 := by
    simp_rw [hm]
    exact row_energy S hS g q p hq
  have h := weighted_cauchy p.range q.range m (row_energy T hT f p q hp) hc
  have he : ⟪f, T g⟫_ℝ = ∑ i ∈ p.range, ∑ j ∈ q.range, i * (j * m i j) := by
    rw [expand f p hp, sum_inner, expand g q hq]
    simp only [real_inner_smul_left]
    simp only [map_sum, map_smul, inner_sum,
      real_inner_smul_right, Finset.mul_sum, m]
  rw [he]
  exact le_of_sq_le_sq (h.trans_eq (by ring)) (by positivity)

include hK hadj hT hS in
/-- If an operator and its adjoint map the L∞ unit ball into the ball of
radius K, then the L² operator norm is at most K. -/
public theorem opNorm_le_of_adjoint_bounds : ‖T‖ ≤ K := by
  have h : ∀ f g : Lp ℝ 2 μ, ⟪f, T g⟫_ℝ ≤ ‖f‖ * (K * ‖g‖) := by
    intro u v
    refine (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ) (p := 2)
      ENNReal.ofNat_ne_top).induction_on₂
        (p := fun f g => ⟪f, T g⟫_ℝ ≤ ‖f‖ * (K * ‖g‖)) ?_ ?_ u v
    · exact isClosed_le (continuous_fst.inner (T.continuous.comp continuous_snd))
        (continuous_fst.norm.mul (continuous_const.mul continuous_snd.norm))
    · intro f g
      exact simple_bound T S hK hadj hT hS _ _ _ _
        (Lp.simpleFunc.toSimpleFunc_eq_toFun f).symm
        (Lp.simpleFunc.toSimpleFunc_eq_toFun g).symm
  apply T.opNorm_le_bound hK
  intro g
  rcases (norm_nonneg (T g)).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg hK (norm_nonneg _)
  have ht := h (T g) g
  rw [real_inner_self_eq_norm_mul_norm] at ht
  exact le_of_mul_le_mul_left ht hz

end SpontaneousStochasticity.UniformRates.Interpolation
