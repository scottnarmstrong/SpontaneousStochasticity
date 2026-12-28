module

public import SpontaneousStochasticity.Deductions.Interior.Stopping
import SpontaneousStochasticity.Yaglom.SmoothScalar.Velocity
import Mathlib.Analysis.Calculus.MeanValue

/-! # Stopping the smooth generator formula of Proposition 7.8 -/

public section

namespace SpontaneousStochasticity.Deductions.Interior

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set Filter
open Brown PathResults TopologicalSpace Yaglom
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

theorem drift_smooth (h : SmoothStream d) :
    ContDiff ℝ (⊤ : ℕ∞) (drift h) :=
  (streamVelocity_smooth_compact_divergence_free h).1

theorem drift_lipschitz (h : SmoothStream d) :
    ∃ C : ℝ≥0, LipschitzWith C (drift h) := by
  have hc : HasCompactSupport (drift h) :=
    (streamVelocity_smooth_compact_divergence_free h).2.1
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    ((drift_smooth h).continuous_fderiv (by simp))
  exact ⟨⟨C, (norm_nonneg _).trans (hC 0)⟩, lipschitzWith_of_nnnorm_fderiv_le
    ((drift_smooth h).differentiable (by simp)) fun x => hC x⟩

theorem source_continuous (h : SmoothStream d) (ν a : ℝ) {u : Vec d → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) : Continuous (discountedSource h ν a u) := by
  have hd := hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  refine ((continuous_const.mul hu.continuous).sub (continuous_const.mul ?_)).sub
    (hd.continuous.clm_apply (drift_smooth h).continuous)
  exact continuous_finsetSum _ fun i _ =>
    ((hd.clm_apply contDiff_const).continuous_fderiv (by simp)).clm_apply continuous_const

theorem source_compact (h : SmoothStream d) (ν a : ℝ) {u : Vec d → ℝ}
    (hc : HasCompactSupport u) : HasCompactSupport (discountedSource h ν a u) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hout
  have he : u =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hout) fun _ hy =>
      image_eq_zero_of_notMem_tsupport hy
  have hd : fderiv ℝ u =ᶠ[𝓝 x] fun _ => 0 := by
    change fderiv ℝ u =ᶠ[𝓝 x] (0 : Vec d → Vec d →L[ℝ] ℝ)
    simpa using he.fderiv (𝕜 := ℝ)
  have hi (i : Fin d) : fderiv ℝ (fun y => fderiv ℝ u y (basisVec i)) x = 0 := by
    have hi' : (fun y => fderiv ℝ u y (basisVec i)) =ᶠ[𝓝 x] fun _ => 0 :=
      hd.mono fun y hy => by simp [hy]
    rw [hi'.fderiv_eq]
    simp
  apply hx
  simp [discountedSource, he.eq_of_nhds, hd.eq_of_nhds, hi]

/-- Proposition 7.8, Step 1, for ambient compact smooth functions. -/
theorem smooth_stop (dyn : dynkinStmt) (hd : 2 ≤ d) {h : SmoothStream d}
    {ν : Ioi (0 : ℝ)} {L : Family d} (hL : markovFamily L) (hX : IsDiffusion h ν L)
    {a : ℝ} (ha : 0 < a) {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hc : HasCompactSupport u) {V : Set (Vec d)} (hV : IsOpen V) (x : Vec d) (t : ℝ≥0) :
    u x = ∫ w, payoff a u (discountedSource h ν a u) (ContinuousPath.exitTimeTrunc V t w) w
      ∂(L x).toMeasure := by
  refine stopped_payoff hL ha hu.continuous (source_continuous h _ _ hu) hc
    (source_compact h _ _ hc) ?_ hV x t
  intro y s
  unfold payoff
  simp_rw [intervalIntegral.integral_of_le s.coe_nonneg]
  exact dyn d hd h ν L hL hX a ha ⟨u, hu, hc, subset_univ _⟩ y s

end SpontaneousStochasticity.Deductions.Interior
