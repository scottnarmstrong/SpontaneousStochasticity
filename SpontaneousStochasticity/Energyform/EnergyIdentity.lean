module

public import SpontaneousStochasticity.Interfaces.Energyform
import SpontaneousStochasticity.Energyform.Cutoff
import SpontaneousStochasticity.Energyform.TestExtension
import SpontaneousStochasticity.Modulus.StreamBounds
import Homogenization.Sobolev.H1.Algebra.H1Function
import Homogenization.Sobolev.Foundations.Cutoff.OpenSet
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Energy identity for the whole-space viscous resolvent -/

public section

namespace SpontaneousStochasticity.Energyform

open Homogenization Homogenization.Book.Ch02 Interfaces.Energyform MeasureTheory
open Filter Set TopologicalSpace
open scoped Distributions ENNReal RealInnerProductSpace Topology

variable {d : ℕ}

private theorem exists_energyform_cutoff (d : ℕ) :
    ∃ χ : 𝓓((⊤ : Opens (Vec d)), ℝ), tsupport (⇑χ) ⊆ {x | vecNorm x < 2} ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, vecNorm x < 1 → χ x = 1) := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph
  let K := T ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  let U := T ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2
  have hK : IsCompact K := T.isCompact_preimage.2 (isCompact_closedBall _ _)
  have hU : IsOpen U := Metric.isOpen_ball.preimage T.continuous
  obtain ⟨χ, hχ, hχ01, hχ1, hχU⟩ :=
    exists_contDiff_one_on_compact_tsupport_subset hK
      (preimage_mono (Metric.closedBall_subset_ball (by norm_num))) hU
  have hχc : HasCompactSupport χ :=
    (T.isCompact_preimage.2 (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)
      ).of_isClosed_subset (isClosed_tsupport χ)
        (hχU.trans (preimage_mono Metric.ball_subset_closedBall))
  refine ⟨⟨χ, hχ, hχc, subset_univ _⟩, ?_, hχ01, ?_⟩
  · intro x hx
    have hu := hχU hx
    change dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) 0 < 2 at hu
    rwa [dist_zero_right] at hu
  · intro x hx
    apply hχ1
    change dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) 0 ≤ 1
    rw [dist_zero_right]
    exact hx.le

private theorem lpNorm_two_sq_eq_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure (Vec d)} {f : Vec d → E} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← toReal_eLpNorm, ← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem tendsto_cutoff_integral (χ : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχ1 : ∀ x, vecNorm x < 1 → χ x = 1)
    {g : Vec d → ℝ} (hg : Integrable g volume) :
    Tendsto (fun r : ℝ => ∫ x, dissipationCutoff (⇑χ) r x ^ 2 * g x) atTop
      (𝓝 (∫ x, g x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |g x|) ?_ ?_ hg.abs ?_
  · exact Eventually.of_forall fun r =>
      ((χ.continuous.comp (continuous_const_smul r⁻¹)).aestronglyMeasurable.pow 2
        ).mul hg.aestronglyMeasurable
  · refine Eventually.of_forall fun r => Eventually.of_forall fun x => ?_
    have h := hχ01 (r⁻¹ • x)
    change |χ (r⁻¹ • x) ^ 2 * g x| ≤ |g x|
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((sq_le_one_iff_abs_le_one _).2
      (by rw [abs_of_nonneg h.1]; exact h.2))
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 (vecNorm x))] with r hr
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hr.le)
    have harg : vecNorm (r⁻¹ • x) < 1 := by
      change ‖r⁻¹ • (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ < 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr0.le), ← div_eq_inv_mul]
      exact (div_lt_one hr0).2 ((le_max_right _ _).trans_lt hr)
    simp only [dissipationCutoff, hχ1 _ harg, one_pow, one_mul]

private theorem cutoff_test_identity {gamma : ℝ}
    (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (lam : ℝ)
    (f : ScalarL2 (Set.univ : Set (Vec d))) (u : H1Function (Set.univ : Set (Vec d)))
    (hw : ∀ φ : 𝓓((⊤ : Opens (Vec d)), ℝ),
      lam * (∫ x, u x * φ x) +
        (∫ x, vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (u.grad x))
          (fun i => fderiv ℝ (⇑φ) x (basisVec i))) = ∫ x, f x * φ x)
    (η : Vec d → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) :
    lam * (∫ x, η x ^ 2 * u x ^ 2) +
      (∫ x, vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (u.grad x))
        (η x ^ 2 • u.grad x + (2 * η x * u x) • (fun i => fderiv ℝ η x (basisVec i)))) =
      ∫ x, η x ^ 2 * (f x * u x) := by
  have hηsq : HasCompactSupport (fun x => η x ^ 2) := by
    simp_rw [pow_two]
    exact HasCompactSupport.mul_right (f' := η) hηc
  let v := u.mulContDiffHasCompactSupport (hη.pow 2) hηsq
  have hv : v.toFun = fun x => η x ^ 2 * u x := H1Function.mulContDiffHasCompactSupport_toFun ..
  have hvD (x : Vec d) : v.grad x = η x ^ 2 • u.grad x +
      (2 * η x * u x) • (fun i => fderiv ℝ η x (basisVec i)) := by
    funext i
    dsimp only [v]
    rw [H1Function.mulContDiffHasCompactSupport_grad]
    have hder := ((hη.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv
    dsimp only
    rw [hder]
    simp only [smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      show 2 - 1 = (1 : ℕ) by decide, pow_one]
    ring
  have hvc : HasCompactSupport (⇑v) := by
    rw [show (⇑v) = v.toFun from rfl, hv]
    exact hηsq.mul_right
  let load (x : Vec d) : ℝ := f x - lam * u x
  have hload : MemL2On Set.univ load := (Lp.memLp f).sub (u.memL2.const_mul lam)
  have htest (w : Vec d → ℝ) (hwL : MemL2On Set.univ w) :
      ∫ x, load x * w x = (∫ x, f x * w x) - lam * (∫ x, u x * w x) := by
    have h₁ := (Lp.memLp f).integrable_mul hwL
    have h₂ := (u.memL2.integrable_mul hwL).const_mul lam
    simp only [Measure.restrict_univ] at h₁ h₂
    simp only [load, sub_mul, mul_assoc]
    exact (integral_sub h₁ h₂).trans (by rw [integral_const_mul]; rfl)
  have hw' (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
      (∫ x in (⊤ : Opens (Vec d)), load x * φ x) =
        ∫ x in (⊤ : Opens (Vec d)),
          vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (u.grad x))
            (fun i => fderiv ℝ (⇑φ) x (basisVec i)) := by
    rw [Opens.coe_top, Measure.restrict_univ, htest _ (by
      simpa only [Measure.restrict_univ] using φ.continuous.memLp_of_hasCompactSupport
        (p := 2) φ.hasCompactSupport)]
    linarith only [hw φ]
  have hloc (K : Set (Vec d)) : MemL2On K (⇑u) ∧ MemL2On K load ∧ GradMemL2On K u.grad := by
    have hm := Measure.restrict_mono (μ := (volume : Measure (Vec d))) (subset_univ K) le_rfl
    exact ⟨u.memL2.mono_measure hm, hload.mono_measure hm,
      fun i => (u.gradMemL2 i).mono_measure hm⟩
  have he := dissTestExtensionStmt_cond d hd ⊤ gamma hg j nu (⇑u) load u.grad
    u.hasWeakGradient (fun K _ _ => hloc K) hw' v hvc (subset_univ _)
  simp only [Opens.coe_top, Measure.restrict_univ, htest _ v.memL2, hvD] at he
  rw [show (∫ x, f x * v x) = ∫ x, η x ^ 2 * (f x * u x) from integral_congr_ae
    (Eventually.of_forall fun x => by change f x * v.toFun x = _; rw [hv]; ring)] at he
  rw [show (∫ x, u x * v x) = ∫ x, η x ^ 2 * u x ^ 2 from integral_congr_ae
    (Eventually.of_forall fun x => by change u x * v.toFun x = _; rw [hv]; ring)] at he
  linarith only [he]

/-- Test the weak resolvent equation by the cutoff squared times the
solution and send the cutoff radius to infinity. -/
theorem dissResolventEnergyStmt_cond : dissResolventEnergyStmt := by
  intro d hd gamma hg j nu lam _hlam f u hu
  obtain ⟨χ, hχsupp, hχ01, hχ1⟩ := exists_energyform_cutoff d
  obtain ⟨C, _hC, hcut⟩ := dissCutoffStmt_cond d hd χ hχsupp hχ01 hχ1
  obtain ⟨B, hB, hstream⟩ := Modulus.anchoredStream_quantitative_bounds hg
  obtain ⟨A, hA, hAw⟩ := j.property
  have hj := (hstream j A ⟨hA, hAw⟩).2.1
  let J := B * A
  have hJ : 0 ≤ J := mul_nonneg hB.le hA
  let η (r : ℝ) := dissipationCutoff (⇑χ) r
  let w : H1Function (Set.univ : Set (Vec d)) :=
    ⟨⇑u.1, fun x => WithLp.ofLp (u.2 x), Lp.memLp u.1, fun i => by
      change MemLp (fun x => WithLp.ofLp (u.2 x) i) 2 (volume.restrict Set.univ)
      have hm : volume.restrict (Set.univ : Set (Vec d)) ≤ volume := Measure.restrict_le_self
      let L := (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap
      exact (L.comp_memLp' (Lp.memLp u.2)).mono_measure hm, hu.1⟩
  have hw : MemLp (⇑w) 2 volume := by simpa only [MemL2On, Measure.restrict_univ] using w.memL2
  have hf : MemLp (⇑f) 2 volume := by simpa only [Measure.restrict_univ] using Lp.memLp f
  have hη (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (η r) :=
    χ.contDiff.comp (contDiff_id.const_smul _)
  have hηc {r : ℝ} (hr : 0 < r) : HasCompactSupport (η r) :=
    χ.hasCompactSupport.comp_isClosedEmbedding
      (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')).isClosedEmbedding
  let U (r : ℝ) := ∫ x, η r x ^ 2 * w x ^ 2
  let V (r : ℝ) := ∫ x, η r x ^ 2 * ‖u.2 x‖ ^ 2
  let F (r : ℝ) := ∫ x, η r x ^ 2 * (f x * w x)
  have hestimate : ∀ᶠ r : ℝ in atTop, |lam * U r + nu.1 * V r - F r| ≤
      C * (nu.1 + J) * Real.rpow r (-(1 : ℝ) / 2) * lpNorm w.toFun 2 volume *
        lpNorm (⇑u.2) 2 volume := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have ht := cutoff_test_identity hd hg j nu lam f w hu.2 (η r) (hη r) (hηc hr0)
    have hc := hcut gamma hg j J hJ hj nu w r hr
    have hV : V r = lpNorm (fun x => η r x • u.2 x) 2 volume ^ 2 := by
      have hηu : MemLp (fun x => η r x • u.2 x) 2 volume := by
        refine (Lp.memLp u.2).of_le ((hη r).continuous.aestronglyMeasurable.smul
          (Lp.memLp u.2).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
        have hp : 0 ≤ η r x ∧ η r x ≤ 1 := hχ01 (r⁻¹ • x)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hp.2
      rw [lpNorm_two_sq_eq_integral hηu]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    let I := ∫ x, vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (w.grad x))
      (η r x ^ 2 • w.grad x + (2 * η r x * w x) • (fun i => fderiv ℝ (η r) x (basisVec i)))
    change lam * U r + I = F r at ht
    change |I - nu.1 * lpNorm (fun x => η r x • u.2 x) 2 volume ^ 2| ≤ _ at hc
    rw [← hV] at hc
    rwa [show lam * U r + nu.1 * V r - F r = -(I - nu.1 * V r) by linarith only [ht], abs_neg]
  have hU := tendsto_cutoff_integral χ hχ01 hχ1 hw.integrable_sq
  have hV := tendsto_cutoff_integral χ hχ01 hχ1
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp u.2).aestronglyMeasurable).1 (Lp.memLp u.2))
  have hF := tendsto_cutoff_integral χ hχ01 hχ1 (hf.integrable_mul hw)
  have hdiff := ((hU.const_mul lam).add (hV.const_mul nu.1)).sub hF
  have hrate : Tendsto (fun r : ℝ => Real.rpow r (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
    rw [neg_div]
    exact tendsto_rpow_neg_atTop (by norm_num)
  have hright := ((hrate.const_mul (C * (nu.1 + J))).mul_const
    (lpNorm w.toFun 2 volume)).mul_const (lpNorm (⇑u.2) 2 volume)
  simp only [mul_zero, zero_mul] at hright
  have hzero := le_of_tendsto_of_tendsto hdiff.abs hright hestimate
  have he := abs_eq_zero.1 (le_antisymm hzero (abs_nonneg _))
  have huNorm : ‖u.1‖ ^ 2 = ∫ x, w x ^ 2 := by
    rw [Lp.norm_def]
    change lpNorm w.toFun 2 (volume.restrict Set.univ) ^ 2 = _
    have hvol : lpNorm w.toFun 2 (volume.restrict Set.univ) = lpNorm w.toFun 2 volume :=
      congrArg (lpNorm w.toFun 2) Measure.restrict_univ
    rw [hvol, lpNorm_two_sq_eq_integral hw]
    simp only [Real.norm_eq_abs, sq_abs]
  have hdNorm : ‖u.2‖ ^ 2 = ∫ x, ‖u.2 x‖ ^ 2 := by
    rw [Lp.norm_def]
    exact lpNorm_two_sq_eq_integral (Lp.memLp u.2)
  rw [huNorm, hdNorm]
  exact sub_eq_zero.mp he

end SpontaneousStochasticity.Energyform
