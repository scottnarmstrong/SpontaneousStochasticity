module

public import SpontaneousStochasticity.Deductions.InterfacesViscous
import all SpontaneousStochasticity.Yaglom.BalanceLimit.Approximation
import SpontaneousStochasticity.Resolvent.Killed.MeasurableClass
import SpontaneousStochasticity.Modulus.StreamBounds
import Algsuperdiff.Section5.Support.ShellPerturbation
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Measurable mollification and uniform growth in Proposition 7.8 -/

public section

namespace SpontaneousStochasticity.Deductions.Approximation

open Filter Function Homogenization MeasureTheory Metric Set Yaglom
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem stream_growth {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n x, ‖convolvedStream n (anchoredStream hg j) x‖ ≤
      C * Real.sqrt (1 + ‖x‖) := by
  obtain ⟨B, hB, hbound⟩ := Modulus.anchoredStream_quantitative_bounds hg
  obtain ⟨A, hA⟩ := j.2
  have hw : Modulus.omegaRegWitness j.1 γ A := hA
  have hA₀ := hw.1
  let C := (1 + B * A) * Real.sqrt (1 + Real.sqrt d)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, fun n x => ?_⟩
  let b := (streamMollifier (d := d) n).normed volume
  let M := C * Real.sqrt (1 + ‖x‖)
  have hb : ∀ y, 0 ≤ b y := (streamMollifier n).nonneg_normed
  change ‖∫ y, b y • compactStream n (anchoredStream hg j) (x - y)‖ ≤ M
  calc
    _ ≤ ∫ y, b y * M := by
      apply norm_integral_le_of_norm_le ((streamMollifier n).integrable_normed.mul_const M)
      refine .of_forall fun y => ?_
      by_cases hy : b y = 0
      · rw [hy, zero_smul, norm_zero]
        exact mul_nonneg (hb y) (by unfold M; positivity)
      have hy' : y ∈ support b := hy
      rw [show support b = ball 0 (streamMollifier n).rOut from
        (streamMollifier n).support_normed_eq, mem_ball, dist_zero_right] at hy'
      have hy₁ : ‖y‖ ≤ 1 := hy'.le.trans (inv_le_one_of_one_le₀
        (by change 1 ≤ (n : ℝ) + 1; simp))
      rw [norm_smul, Real.norm_of_nonneg (hb y), compactStream, norm_smul,
        Real.norm_of_nonneg (streamCutoff n).nonneg]
      apply mul_le_mul_of_nonneg_left _ (hb y)
      refine (mul_le_of_le_one_left (norm_nonneg _) (streamCutoff n).le_one).trans ?_
      refine (Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _).trans
        (((hbound j A hw).2.1 (x - y)).trans ?_)
      unfold M C
      rw [mul_assoc (1 + B * A), ← Real.sqrt_mul (by positivity : 0 ≤ 1 + Real.sqrt d)]
      apply mul_le_mul (by linarith : B * A ≤ 1 + B * A) (Real.sqrt_le_sqrt ?_)
        (Real.sqrt_nonneg _) (by positivity)
      have hh := (Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm (x - y)).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le x y).trans
          (add_le_add_right hy₁ _)) (Real.sqrt_nonneg _))
      linarith only [hh, norm_nonneg x]
    _ = M := by rw [integral_mul_const, (streamMollifier n).integral_normed, one_mul]

private theorem measurable_convolution {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32) (n : ℕ) :
    Measurable (fun p : OmegaReg d γ × Vec d => convolvedStream n (anchoredStream hg p.1) p.2) := by
  let b := (streamMollifier (d := d) n).normed volume
  have hm : Measurable (fun p : (OmegaReg d γ × Vec d) × Vec d =>
      b p.2 • compactStream n (anchoredStream hg p.1.1) (p.1.2 - p.2)) := by
    have hu : Measurable (fun p : (OmegaReg d γ × Vec d) × Vec d => p.1.2 - p.2) :=
      (measurable_snd.comp measurable_fst).sub measurable_snd
    exact ((streamMollifier n).continuous_normed.measurable.comp measurable_snd).smul
      (((streamCutoff n).continuous.measurable.comp hu).smul
        ((Resolvent.killed_anchoredStream_measurable hg).comp
          ((measurable_fst.comp measurable_fst).prodMk hu)))
  let : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have hi := hm.stronglyMeasurable.integral_prod_right' (ν := volume)
  exact @StronglyMeasurable.measurable _ _ _ _ _ _ _ (by assumption) hi

private theorem measurable_drift {Ω : Type} [MeasurableSpace Ω] (H : Ω → SmoothStream d)
    (hm : Measurable (fun p : Ω × Vec d => (H p.1).1 p.2)) :
    Measurable (uncurry (fun j => drift (H j))) := by
  refine measurable_pi_iff.mpr fun k => ?_
  unfold uncurry drift
  apply Finset.measurable_sum
  intro i _
  let f (p : Ω × Vec d) := (H p.1).1 p.2 i k
  have hf : Measurable f := (measurable_pi_apply k).comp ((measurable_pi_apply i).comp hm)
  obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[≠] (0 : ℝ))
  apply measurable_of_tendsto_metrizable' atTop (f := fun n (p : Ω × Vec d) =>
    (t n)⁻¹ • (f (p.1, p.2 + t n • basisVec i) - f p))
  · intro n
    exact (measurable_const (a := (t n)⁻¹)).smul ((hf.comp (measurable_fst.prodMk
      (measurable_snd.add measurable_const))).sub hf)
  apply tendsto_pi_nhds.mpr
  intro p
  let L : Mat d →L[ℝ] ℝ :=
    (show Mat d →ₗ[ℝ] ℝ from
      { toFun := fun M => M i k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).toContinuousLinearMap
  have hd : DifferentiableAt ℝ (fun y => (H p.1).1 y i k) p.2 :=
    L.differentiableAt.comp p.2 ((H p.1).2.1.differentiable (by simp) p.2)
  exact (hd.hasFDerivAt.hasLineDerivAt (basisVec i)).tendsto_slope_zero.comp ht

/-- The smooth streams of Proposition 7.8 have jointly measurable column
divergences and a common square-root growth bound for each regular sample. -/
theorem smoothApproximation : smoothApproximationStmt := by
  intro d _ γ hg
  let H (n : ℕ) (j : OmegaReg d γ) : SmoothStream d :=
    ⟨convolvedStream n (anchoredStream hg j),
      convolvedStream_smooth n (Viscous.anchoredStream_continuous hg j),
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        (convolvedStream_support n (anchoredStream hg j)),
      convolvedStream_skew n (Viscous.anchoredStream_continuous hg j)
        (Viscous.anchoredStream_skew hg j)⟩
  exact ⟨H, fun n => measurable_drift (H n) (measurable_convolution hg n),
    fun j => ⟨convolvedStream_locallyUniformly (Viscous.anchoredStream_continuous hg j),
      stream_growth hg j⟩⟩

end SpontaneousStochasticity.Deductions.Approximation
