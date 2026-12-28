module

public import Homogenization.Sobolev.H1.Definitions
import Homogenization.Sobolev.H1.Algebra.H1Function
import SpontaneousStochasticity.Fractional.BesselNorm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! H¹ approximation by cutoffs with growing support. -/

public section

namespace SpontaneousStochasticity.Yaglom

open Filter Function Homogenization MeasureTheory Set
open scoped ENNReal Topology

variable {d : ℕ}

private theorem tendsto_eLpNorm_two_zero_of_dominated {X : Type*} [MeasurableSpace X]
    {m : Measure X} {f : ℕ → X → ℝ} {g : X → ℝ} (hg : MemLp g 2 m)
    (hf : ∀ n, AEStronglyMeasurable (f n) m) (hbound : ∀ n, ∀ᵐ x ∂m, ‖f n x‖ ≤ ‖g x‖)
    (hzero : ∀ᵐ x ∂m, ∀ᶠ n in atTop, f n x = 0) :
    Tendsto (fun n => eLpNorm (f n) 2 m) atTop (𝓝 0) := by
  let F (n : ℕ) (x : X) := ‖f n x‖ₑ ^ (2 : ℕ)
  let G (x : X) := ‖g x‖ₑ ^ (2 : ℕ)
  have hfin : (∫⁻ x, G x ∂m) ≠ ∞ := by
    rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq m g hg.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hg.eLpNorm_ne_top
  have hFG (n : ℕ) : F n ≤ᵐ[m] G := (hbound n).mono fun x hx =>
    pow_le_pow_left' (by rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx) _
  have hlim : ∀ᵐ x ∂m, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ≥0∞)) := by
    filter_upwards [hzero] with x hx
    apply tendsto_const_nhds.congr'
    exact hx.mono fun n hn => by simp [F, hn]
  have h := tendsto_lintegral_of_dominated_convergence' G
    (fun n => (hf n).enorm.pow_const (2 : ℕ)) hFG hfin hlim
  simp only [lintegral_zero] at h
  have hsq (n : ℕ) : (∫⁻ x, F n x ∂m) = eLpNorm (f n) 2 m ^ (2 : ℕ) :=
    Fractional.lintegral_enorm_sq_eq_eLpNorm_sq m (f n) (hf n)
  have h' : Tendsto (fun n => eLpNorm (f n) 2 m ^ (2 : ℕ)) atTop (𝓝 0) :=
    h.congr (fun n => hsq n)
  have hr := h'.ennrpow_const (1 / 2)
  simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] using hr

private noncomputable def cutoffBump (d : ℕ) : ContDiffBump (0 : Vec d) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def cutoffScale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem cutoffScale_pos (n : ℕ) : 0 < cutoffScale n := by
  unfold cutoffScale
  positivity

private theorem cutoffScale_le_one (n : ℕ) : cutoffScale n ≤ 1 := by
  unfold cutoffScale
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private noncomputable def cutoff (d n : ℕ) (x : Vec d) : ℝ :=
  cutoffBump d (cutoffScale n • x)

private theorem cutoff_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff d n) := by
  change ContDiff ℝ (⊤ : ℕ∞) ((⇑(cutoffBump d)) ∘ (fun x : Vec d => cutoffScale n • x))
  exact (cutoffBump d).contDiff.comp ((contDiff_id : ContDiff ℝ _ (id : Vec d → Vec d)).const_smul _)

private theorem cutoff_compact (n : ℕ) : HasCompactSupport (cutoff d n : Vec d → ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec d) (2 / cutoffScale n))
  intro x hx
  have hm : cutoffScale n • x ∈ support (cutoffBump d : Vec d → ℝ) := hx
  rw [(cutoffBump d).support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (cutoffScale_pos n).le] at hm
  exact Metric.mem_closedBall.mpr (by
    rw [dist_zero_right, le_div_iff₀ (cutoffScale_pos n), mul_comm]
    exact hm.le)

private theorem cutoff_eventually_one (x : Vec d) :
    ∀ᶠ n in atTop, cutoff d n =ᶠ[𝓝 x] fun _ => 1 := by
  have hscale : Tendsto cutoffScale atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
    simpa only [cutoffScale, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hx : Tendsto (fun n => cutoffScale n • x) atTop (𝓝 (0 : Vec d)) := by
    simpa only [zero_smul] using hscale.smul (tendsto_const_nhds (x := x) (f := (atTop : Filter ℕ)))
  filter_upwards [hx (Metric.ball_mem_nhds (0 : Vec d) zero_lt_one)] with n hn
  have hc : Continuous (fun y : Vec d => cutoffScale n • y) := by
    change Continuous (cutoffScale n • (id : Vec d → Vec d))
    exact continuous_id.const_smul _
  exact ((cutoffBump d).eventuallyEq_one_of_mem_ball hn).comp_tendsto hc.continuousAt

private theorem cutoff_deriv_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x (i : Fin d), ‖fderiv ℝ (cutoff d n) x (basisVec i)‖ ≤ C * ‖basisVec i‖ := by
  let b := cutoffBump d
  obtain ⟨C, hC, hbound⟩ := b.hasCompactSupport.exists_bound_iteratedFDeriv b.contDiff 1
  refine ⟨C, hC, ?_⟩
  intro n x i
  have h := ((b.contDiff : ContDiff ℝ (⊤ : ℕ∞) (⇑b)).differentiable (by simp) (cutoffScale n • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul (cutoffScale n))
  change ‖fderiv ℝ (⇑b ∘ (fun y : Vec d => cutoffScale n • y)) x (basisVec i)‖ ≤ _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, norm_smul, Real.norm_of_nonneg (cutoffScale_pos n).le]
  have hb : ‖fderiv ℝ (⇑b) (cutoffScale n • x)‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_one] using hbound 1 le_rfl (cutoffScale n • x)
  exact (mul_le_of_le_one_left (norm_nonneg _) (cutoffScale_le_one n)).trans
    (((fderiv ℝ (⇑b) (cutoffScale n • x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))

/-- Cutoffs of a whole-space H¹ representative converge in value and in each weak derivative. -/
theorem exists_yaglom_cutoff_h1 (u : H1Function (univ : Set (Vec d))) :
    ∃ v : ℕ → H1Function (univ : Set (Vec d)),
      (∀ n, HasCompactSupport (⇑(v n))) ∧
      Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2 volume) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => (v n).grad x i - u.grad x i) 2 volume) atTop (𝓝 0) := by
  let v (n : ℕ) := u.mulContDiffHasCompactSupport (cutoff_smooth n) (cutoff_compact n)
  have hval (n : ℕ) : (⇑(v n)) = fun x => cutoff d n x * u x :=
    u.mulContDiffHasCompactSupport_toFun _ _
  have hgrad (n : ℕ) : (v n).grad = fun x i =>
      cutoff d n x * u.grad x i + u x * fderiv ℝ (cutoff d n) x (basisVec i) :=
    u.mulContDiffHasCompactSupport_grad _ _
  have hmem : MemLp (⇑u) 2 volume := by simpa only [MemL2On, Measure.restrict_univ] using u.memL2
  have hg (i : Fin d) : MemLp (fun x => u.grad x i) 2 volume := by
    simpa only [MemL2On, Measure.restrict_univ] using u.gradMemL2 i
  have hη (n : ℕ) (x : Vec d) : ‖cutoff d n x - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    have h₀ : 0 ≤ cutoff d n x := (cutoffBump d).nonneg
    have h₁ : cutoff d n x ≤ 1 := (cutoffBump d).le_one
    constructor <;> linarith
  refine ⟨v, fun n => ?_, ?_, fun i => ?_⟩
  · rw [hval]
    apply HasCompactSupport.of_support_subset_isCompact (cutoff_compact (d := d) n).isCompact
    exact (support_mul_subset_left _ _).trans (subset_tsupport _)
  · apply tendsto_eLpNorm_two_zero_of_dominated hmem
    · intro n
      have hv : MemLp (⇑(v n)) 2 volume := by simpa only [MemL2On, Measure.restrict_univ] using (v n).memL2
      exact (hv.sub hmem).aestronglyMeasurable
    · intro n
      exact .of_forall fun x => by
        rw [hval, show cutoff d n x * u x - u x = (cutoff d n x - 1) * u x by ring, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hη n x)
    · exact .of_forall fun x => (cutoff_eventually_one x).mono fun n hn => by
        rw [hval]
        change cutoff d n x * u x - u x = 0
        rw [hn.eq_of_nhds, one_mul, sub_self]
  · obtain ⟨C, hC, hbound⟩ := cutoff_deriv_bound d
    let B := C * ‖basisVec i‖
    have hB : 0 ≤ B := by positivity
    let G (x : Vec d) := ‖u.grad x i‖ + B * ‖u x‖
    have hG : MemLp G 2 volume := (hg i).norm.add (hmem.norm.const_mul B)
    apply tendsto_eLpNorm_two_zero_of_dominated hG
    · intro n
      have hv : MemLp (fun x => (v n).grad x i) 2 volume := by
        simpa only [MemL2On, Measure.restrict_univ] using (v n).gradMemL2 i
      exact (hv.sub (hg i)).aestronglyMeasurable
    · intro n
      exact .of_forall fun x => by
        rw [hgrad n, Real.norm_of_nonneg
          (add_nonneg (norm_nonneg _) (mul_nonneg hB (norm_nonneg _)) : 0 ≤ G x)]
        calc
          _ = ‖(cutoff d n x - 1) * u.grad x i + u x * fderiv ℝ (cutoff d n) x (basisVec i)‖ := by
            congr 1
            ring
          _ ≤ ‖(cutoff d n x - 1) * u.grad x i‖ + ‖u x * fderiv ℝ (cutoff d n) x (basisVec i)‖ :=
            norm_add_le _ _
          _ ≤ G x := by
            rw [norm_mul, norm_mul, mul_comm ‖u x‖]
            exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hη n x))
              (mul_le_mul_of_nonneg_right (hbound n x i) (norm_nonneg _))
    · exact .of_forall fun x => (cutoff_eventually_one x).mono fun n hn => by
        have hder := hn.fderiv_eq (𝕜 := ℝ)
        change (v n).grad x i - u.grad x i = 0
        rw [hgrad n]
        change cutoff d n x * u.grad x i + u x * fderiv ℝ (cutoff d n) x (basisVec i) - u.grad x i = 0
        have hconst : fderiv ℝ (fun _ : Vec d => (1 : ℝ)) x = 0 :=
          (hasFDerivAt_const (1 : ℝ) x).fderiv
        rw [hn.eq_of_nhds, hder, hconst, zero_apply, mul_zero, add_zero, one_mul, sub_self]

end SpontaneousStochasticity.Yaglom
