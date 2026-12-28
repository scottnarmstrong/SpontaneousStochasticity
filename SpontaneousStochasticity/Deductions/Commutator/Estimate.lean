module

public import SpontaneousStochasticity.Deductions.Commutator.Scales

/-! # Uniform scalar band bounds for Lemma 10.8 -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open scoped SchwartzMap Convolution ContDiff
open MeasureTheory.Measure Function LineDeriv TemperedDistribution

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

open scoped Real

theorem modulus_nonneg (γ : ℝ) (l : ℕ) : 0 ≤ endpointModulus γ l := by
  unfold endpointModulus; positivity

theorem coeff_nonneg (γ : ℝ) (u : L²) (l : ℕ) : 0 ≤ coeff γ u l := by
  unfold coeff; positivity

theorem kernel_cost {γ : ℝ} (hg : γ ≤ 1) {n l : ℕ} (h : n ≤ l) (u : L²) :
    (2 ^ n * endpointModulus γ n + 2 ^ l * endpointModulus γ l) * ‖band u l‖ ≤
      2 * (cost γ n * endpointKernel γ (endpointLag n l) * coeff γ u l) := by
  have he := mul_le_mul_of_nonneg_right (endpoint_high_kernel_scale hg h)
    (coeff_nonneg γ u l)
  rw [mul_assoc, coeff, ← mul_assoc ((2 : ℝ) ^ _ : ℝ) _ ‖band u l‖, neg_mul,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero, one_mul] at he
  exact he.trans_eq (by unfold cost coeff; ring)

theorem scalar_high {N L A V U D : ℝ} {n l : ℕ} (h : n ≤ l) (hN : 0 ≤ N)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hv : V ≤ 4 * π * 2 ^ l * U) :
    (A*L + A*L) * V + ((A*L + A*N + A*L) * (2 ^ n * D) * U + (2 ^ l * D * (A*L)) * U) ≤
      A * (8 * π + 3 * D) * ((2 ^ n * N + 2 ^ l * L) * U) := by
  have hl := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
  have hx := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ A * L + A * L)
  have hy := mul_le_mul_of_nonneg_right hl (show 0 ≤ A * L * D * U by positivity)
  linarith only [hx, hy, show 0 ≤ A * (8 * π + 2 * D) * 2 ^ n * N * U by positivity]

@[expose] def derivCost (a : E → ℝ) (m : E) := ∫ z, ‖derivKernel a m z‖

theorem derivCost_nonneg (a : E → ℝ) (m : E) : 0 ≤ derivCost a m :=
  integral_nonneg fun _ => norm_nonneg _

@[expose] def commCost (a : E → ℝ) (A : ℝ) (m : E) := 2 * (A * (8 * π + 3 * derivCost a m))

/-- The uniform estimate on a single scalar commutator band. -/
theorem comm_scale {a b : E → ℝ} (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Metric.closedBall 0 1) (hn : ∀ x, 0 ≤ a x) (hi : (∫ x, a x) = 1)
    (hb : Continuous b) {γ A : ℝ} (hg : γ ≤ 1) (hA : 0 ≤ A)
    (h : ∀ l x y, ‖y-x‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖b y - b x‖ ≤ A * endpointModulus γ l)
    (u : L²) {m : E} (n l : ℕ) {v : L²} (hv : lineDerivOp m (ι₂ (band u l)) = ι₂ v)
    (hnv : ‖v‖ ≤ 4 * π * (2 : ℝ) ^ l * ‖band u l‖) :
    MemLp (comm (kernel a n) b v) 2 volume ∧
    lpNorm (comm (kernel a n) b v) 2 volume ≤ commCost a A m * cost γ n *
      (endpointKernel γ (endpointLag n l) * coeff γ u l) := by
  have ht := low ha hs hn hi hb v n (mul_nonneg hA (modulus_nonneg γ n)) (h n)
  refine ⟨ht.1, ?_⟩
  have hd := derivCost_nonneg a m
  have hn' := modulus_nonneg γ n
  have hl' := modulus_nonneg γ l
  rcases le_total l n with hh|hh
  · have H := mul_le_mul_of_nonneg_right (endpoint_low_scale γ hh) (coeff_nonneg γ u l)
    apply ht.2.trans
    refine (mul_le_mul_of_nonneg_left hnv (mul_nonneg hA hn')).trans ?_
    rw [mul_assoc (4 * π), freq_coeff]
    unfold commCost cost
    have H' := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ A * (4 * π))
    have hp : 0 ≤ cost γ n * (endpointKernel γ (endpointLag n l) * coeff γ u l) := by
      unfold cost endpointKernel coeff
      positivity
    have hc : A * (4 * π) ≤ 2 * (A * (8 * π + 3 * derivCost a m)) := by
      rw [← mul_assoc 2 A, mul_comm 2 A, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hA
      linarith [Real.pi_pos]
    calc
      _ = A * (4 * π) * (endpointModulus γ n * freq γ l * coeff γ u l) := by ring
      _ ≤ _ := H'
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right hc hp using 1 <;> unfold cost <;> ring
  · have H := high ha hs hn hi hb hv n l (mul_nonneg hA hn') (mul_nonneg hA hl') (h n) (h l)
    refine H.trans ((scalar_high hh hn' hl' hA (norm_nonneg _) hd hnv).trans ?_)
    exact (mul_le_mul_of_nonneg_left (kernel_cost hg hh u)
      (by positivity : 0 ≤ A * (8 * π + 3 * derivCost a m))).trans_eq (by unfold commCost; ring)

end

end SpontaneousStochasticity.Deductions.Commutator
