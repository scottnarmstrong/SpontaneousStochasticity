module

public import SpontaneousStochasticity.Grad.BoundedSolve
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Truncated skew coefficients

The cutoff equals one up to radius `R` and vanishes at and above `2R`.
The truncated equation has a bound in terms of the untruncated load.
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The smooth scalar cutoff at radii one and two. -/
@[expose] noncomputable def shellSkewCutoff : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, by norm_num⟩

/-- Smooth truncation of the skew part at radius `R`, in the Hilbert
operator norm. -/
@[expose] noncomputable def shellSkewTruncate (R : ℝ)
    (K : HilbertVec d →L[ℝ] HilbertVec d) : HilbertVec d →L[ℝ] HilbertVec d :=
  shellSkewCutoff (‖K‖ / R) • K

theorem norm_shellSkewTruncate_apply_le (R : ℝ)
    (K : HilbertVec d →L[ℝ] HilbertVec d) (x : HilbertVec d) :
    ‖shellSkewTruncate R K x‖ ≤ ‖K x‖ := by
  change ‖shellSkewCutoff (‖K‖ / R) • K x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg shellSkewCutoff.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) shellSkewCutoff.le_one

theorem shellSkewTruncate_eq_self_of_norm_le {R : ℝ} (hR : 0 < R)
    {K : HilbertVec d →L[ℝ] HilbertVec d} (hK : ‖K‖ ≤ R) :
    shellSkewTruncate R K = K := by
  have hdiv : ‖K‖ / R ≤ 1 := (div_le_one hR).mpr hK
  have hball : ‖K‖ / R ∈ Metric.closedBall (0 : ℝ) shellSkewCutoff.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hR.le)]
    exact hdiv
  rw [shellSkewTruncate, shellSkewCutoff.one_of_mem_closedBall hball, one_smul]

private theorem norm_shellSkewTruncate_le {R : ℝ} (hR : 0 < R)
    (K : HilbertVec d →L[ℝ] HilbertVec d) : ‖shellSkewTruncate R K‖ ≤ 2 * R := by
  by_cases h : 2 * R ≤ ‖K‖
  · have hdiv : 2 ≤ ‖K‖ / R := (le_div_iff₀ hR).2 h
    have hz : shellSkewCutoff (‖K‖ / R) = 0 := by
      apply shellSkewCutoff.zero_of_le_dist
      rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hR.le)]
      exact hdiv
    rw [shellSkewTruncate, hz, zero_smul ℝ K, norm_zero]
    positivity
  · rw [shellSkewTruncate, norm_smul, Real.norm_of_nonneg shellSkewCutoff.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) shellSkewCutoff.le_one).trans (le_of_not_ge h)

private theorem measurable_shellSkewTruncate (R : ℝ)
    {K : ShellSequence d → HilbertVec d →L[ℝ] HilbertVec d} (hK : StronglyMeasurable K) :
    StronglyMeasurable (fun ω => shellSkewTruncate R (K ω)) := by
  have hψ : Continuous (shellSkewCutoff : ℝ → ℝ) := shellSkewCutoff.continuous
  exact (hψ.comp_stronglyMeasurable ((continuous_id.div_const R).comp_stronglyMeasurable hK.norm)).smul hK

/-- The uniform multiplication bound makes the truncated part an
(L^infty) operator field. -/
noncomputable def shellSkewTruncateLp {R : ℝ} (hR : 0 < R)
    {K : ShellSequence d → HilbertVec d →L[ℝ] HilbertVec d} (hK : StronglyMeasurable K) :
    Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure :=
  (memLp_top_of_bound (measurable_shellSkewTruncate R hK).aestronglyMeasurable (2 * R)
    (Eventually.of_forall fun ω => norm_shellSkewTruncate_le hR (K ω))).toLp
    (fun ω => shellSkewTruncate R (K ω))

theorem ae_shellSkewTruncateLp {R : ℝ} (hR : 0 < R)
    {K : ShellSequence d → HilbertVec d →L[ℝ] HilbertVec d} (hK : StronglyMeasurable K) :
    (shellSkewTruncateLp (P := P) hR hK : ShellSequence d → HilbertVec d →L[ℝ] HilbertVec d)
      =ᵐ[P.toMeasure] fun ω => shellSkewTruncate R (K ω) :=
  MemLp.coeFn_toLp _

/-- The stationary equation with the truncated skew part can be solved at
each positive radius. Its bound is independent of that radius. -/
theorem exists_shell_truncated_gradient (hP : ShellLaw d gamma cstar P)
    (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    (ν : ℝ) (hν : 0 < ν) (e : HilbertVec d)
    {K : ShellSequence d → HilbertVec d →L[ℝ] HilbertVec d}
    (hK : StronglyMeasurable K)
    (hskew : ∀ ω x, ⟪K ω x, x⟫_ℝ = 0)
    (he : MemLp (fun ω => K ω e) 2 P.toMeasure)
    (R : ℝ) (hR : 0 < R) :
    ∃ F : shellPotentialSpace P m,
      ν * ‖F‖ ≤ ‖he.toLp (fun ω => K ω e)‖ ∧
      ∀ V : shellPotentialSpace P m,
        (∫ ω, ⟪ν • (e + ((F : ShellGradientL2 P) ω)) +
          shellSkewTruncate R (K ω) (e + ((F : ShellGradientL2 P) ω)),
          (V : ShellGradientL2 P) ω⟫_ℝ ∂P.toMeasure) = 0 := by
  let K' := shellSkewTruncateLp (P := P) hR hK
  have hs : ∀ᵐ ω ∂P.toMeasure, ∀ x : HilbertVec d, ⟪K' ω x, x⟫_ℝ = 0 := by
    filter_upwards [ae_shellSkewTruncateLp (P := P) hR hK] with ω hω x
    rw [show K' ω = shellSkewTruncate R (K ω) from hω]
    change ⟪shellSkewCutoff (‖K ω‖ / R) • K ω x, x⟫_ℝ = 0
    rw [real_inner_smul_left, hskew ω x, mul_zero]
  obtain ⟨F, ⟨hF, hbound⟩, _⟩ := existsUnique_shell_bounded_skew_solution hP m ν hν e K' hs
  have hle : ‖shellBoundedCoefficientOperator K' (Lp.const 2 P.toMeasure e)‖ ≤
      ‖he.toLp (fun ω => K ω e)‖ := by
    have hpt : ∀ᵐ ω ∂P.toMeasure,
        ‖shellBoundedCoefficientOperator K' (Lp.const 2 P.toMeasure e) ω‖ ≤
          1 * ‖he.toLp (fun ω => K ω e) ω‖ := by
      filter_upwards [ae_shellBoundedCoefficientOperator_apply K' (Lp.const 2 P.toMeasure e),
        Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := e), ae_shellSkewTruncateLp (P := P) hR hK,
        he.coeFn_toLp] with ω h₁ h₂ h₃ h₄
      rw [h₁, h₂, show K' ω = shellSkewTruncate R (K ω) from h₃, h₄, one_mul]
      exact norm_shellSkewTruncate_apply_le R (K ω) e
    simpa only [one_mul] using Lp.norm_le_mul_norm_of_ae_le_mul hpt
  refine ⟨F, hbound.trans hle, fun V => ?_⟩
  rw [← hF V]
  exact integral_congr_ae ((ae_shellSkewTruncateLp (P := P) hR hK).mono fun ω hω => by
    exact congrArg (fun A : HilbertVec d →L[ℝ] HilbertVec d =>
      ⟪ν • (e + ((F : ShellGradientL2 P) ω)) + A (e + ((F : ShellGradientL2 P) ω)),
        (V : ShellGradientL2 P) ω⟫_ℝ) hω.symm)

end SpontaneousStochasticity.Grad
