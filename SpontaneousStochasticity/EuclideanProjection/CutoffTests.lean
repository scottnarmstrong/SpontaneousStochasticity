module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compact truncation of smooth L² tests

A fixed smooth bump at increasing radii lets us pass distributional identities
against compact tests to smooth tests with square-integrable first derivatives.
-/

public section

namespace SpontaneousStochasticity.EuclideanProjection

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Smooth compact truncations converge in their first derivative pairings
against arbitrary L² data. The same truncations work for every direction. -/
theorem exists_compact_projectionTests {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ₂ : MemLp φ 2 μ) :
    ∃ ψ : ℕ → E → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n, HasCompactSupport (ψ n)) ∧
      ∀ (v : E) (g : E → ℝ), MemLp g 2 μ →
        MemLp (fun x => fderiv ℝ φ x v) 2 μ →
        Tendsto (fun n => ∫ x, g x * fderiv ℝ (ψ n) x v ∂μ) atTop
          (𝓝 (∫ x, g x * fderiv ℝ φ x v ∂μ)) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let c (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let L (n : ℕ) : E →L[ℝ] E := c n • ContinuousLinearMap.id ℝ E
  let χ (n : ℕ) (x : E) : ℝ := b (L n x)
  let ψ (n : ℕ) (x : E) : ℝ := χ n x * φ x
  have hcpos (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hcle (n : ℕ) : c n ≤ 1 := by
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hbSmooth : ContDiff ℝ (⊤ : ℕ∞) (⇑b) := b.contDiff
  have hχ (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (χ n) := hbSmooth.comp (L n).contDiff
  have hψ (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ n) := (hχ n).mul hφ
  refine ⟨ψ, hψ, ?_, ?_⟩
  · intro n
    apply HasCompactSupport.mul_right
    refine (isCompact_closedBall (0 : E) (b.rOut / c n)).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal ?_ Metric.isClosed_closedBall)
    intro x hx
    have hball : L n x ∈ Metric.ball (0 : E) b.rOut :=
      b.support_eq ▸ hx
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ (hcpos n), mul_comm]
    have hb := Metric.mem_ball.mp hball
    have he : ‖L n x‖ = c n * ‖x‖ := by
      simp only [L, smul_apply, ContinuousLinearMap.id_apply,
        norm_smul, Real.norm_of_nonneg (hcpos n).le]
    exact (by simpa only [dist_zero_right, he] using hb : c n * ‖x‖ < b.rOut).le
  · intro v g hg hD
    obtain ⟨K, hK⟩ := (b.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      (hbSmooth.continuous_fderiv (by simp))
    let A : ℝ := max K 0 * ‖v‖
    have hA : 0 ≤ A := mul_nonneg (le_max_right _ _) (norm_nonneg _)
    have hχD (n : ℕ) (x : E) :
        ‖fderiv ℝ (χ n) x v‖ ≤ A := by
      have he : fderiv ℝ (χ n) x = (fderiv ℝ (⇑b) (L n x)).comp (L n) :=
        (((hbSmooth.differentiable (by simp)) (L n x)).hasFDerivAt.comp x
          (L n).hasFDerivAt).fderiv
      rw [he, ContinuousLinearMap.comp_apply]
      have hL : ‖L n v‖ ≤ ‖v‖ := by
        rw [show L n v = c n • v by rfl, norm_smul, Real.norm_of_nonneg (hcpos n).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (hcle n)
      exact ((fderiv ℝ (⇑b) (L n x)).le_opNorm _).trans
        (mul_le_mul ((hK _).trans (le_max_left _ _)) hL (norm_nonneg _) (le_max_right _ _))
    let M (x : E) : ℝ := ‖g x‖ * (‖fderiv ℝ φ x v‖ + A * ‖φ x‖)
    have hM : Integrable M μ :=
      hg.norm.integrable_mul (hD.norm.add (hφ₂.norm.const_smul A))
    apply tendsto_integral_of_dominated_convergence M
    · intro n
      exact hg.aestronglyMeasurable.mul
        (((hψ n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    · exact hM
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      have hb : ‖χ n x‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (b.nonneg' (L n x))]
        exact b.le_one
      have he : fderiv ℝ (ψ n) x v =
          χ n x * fderiv ℝ φ x v + φ x * fderiv ℝ (χ n) x v := by
        simp only [ψ, fderiv_fun_mul ((hχ n).differentiable (by simp) x)
          (hφ.differentiable (by simp) x), add_apply,
          smul_apply, smul_eq_mul]
      rw [norm_mul, he]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        ‖χ n x * fderiv ℝ φ x v + φ x * fderiv ℝ (χ n) x v‖ ≤
            ‖χ n x‖ * ‖fderiv ℝ φ x v‖ + ‖φ x‖ * ‖fderiv ℝ (χ n) x v‖ := by
          simpa only [norm_mul] using norm_add_le (χ n x * fderiv ℝ φ x v)
            (φ x * fderiv ℝ (χ n) x v)
        _ ≤ _ := by
          have h₁ := mul_le_mul_of_nonneg_right hb (norm_nonneg (fderiv ℝ φ x v))
          have h₂ := mul_le_mul_of_nonneg_left (hχD n x) (norm_nonneg (φ x))
          rw [one_mul] at h₁
          simpa only [mul_comm ‖φ x‖ A] using add_le_add h₁ h₂
    · refine Filter.Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine (eventually_ge_atTop N).mono fun n hn => ?_
      have hx : L n x ∈ Metric.ball (0 : E) b.rIn := by
        have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
        rw [Metric.mem_ball, dist_zero_right,
          show L n x = c n • x by rfl, norm_smul, Real.norm_of_nonneg (hcpos n).le]
        change ((n : ℝ) + 1)⁻¹ * ‖x‖ < 1
        rw [← div_eq_inv_mul, div_lt_one (by positivity)]
        linarith
      have hloc : ψ n =ᶠ[𝓝 x] φ := by
        filter_upwards [(b.eventuallyEq_one_of_mem_ball hx).comp_tendsto
          (L n).continuous.continuousAt] with y hy
        change χ n y = 1 at hy
        simp only [ψ, hy, one_mul]
      exact congrArg (fun D : E →L[ℝ] ℝ => g x * D v) (hloc.fderiv_eq (𝕜 := ℝ)).symm

end SpontaneousStochasticity.EuclideanProjection
