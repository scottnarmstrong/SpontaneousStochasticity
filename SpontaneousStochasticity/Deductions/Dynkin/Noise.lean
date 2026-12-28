module

public import SpontaneousStochasticity.Deductions.InterfacesViscous
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
import SpontaneousStochasticity.Brown.Generator
import SpontaneousStochasticity.Brown.GaussianMoments
import MarkovProcess.Trajectory.DynkinMartingale

/-! # Brownian first moments and the uniform second-order expansion -/

public section

namespace SpontaneousStochasticity.Deductions.Dynkin

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set TopologicalSpace Yaglom
open scoped Distributions ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

local notation "W" => ContinuousPath (Vec d)
local notation "Test" => 𝓓((⊤ : Opens (Vec d)), ℝ)

open Brown ProbabilityTheory MarkovProcess.SubMarkovKernelSemigroup
open scoped ZeroAtInfty

local notation "γ" => Measure.pi (fun _ : Fin d => gaussianReal 0 1)

/-- The absolute first moment of the driving increment. -/
@[expose] def spread (d : ℕ) (ν : Ioi (0 : ℝ)) (t : ℝ≥0) : ℝ :=
  Real.sqrt (brownianVarianceRate ν * t : ℝ≥0) * ∫ z : Vec d, ‖z‖ ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 1))

theorem spread_mono (d : ℕ) (ν : Ioi (0 : ℝ)) : Monotone (spread d ν) := by
  intro s t hst
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr (mul_le_mul_right hst _)))
    (integral_nonneg fun z : Vec d => norm_nonneg z)

theorem spread_zero (d : ℕ) (ν : Ioi (0 : ℝ)) : spread d ν 0 = 0 := by
  simp [spread]

theorem spread_cont (d : ℕ) (ν : Ioi (0 : ℝ)) : Continuous (spread d ν) := by
  unfold spread
  fun_prop

theorem noise_moment (ν : Ioi (0 : ℝ)) (x : Vec d) (t : ℝ≥0) :
    Integrable (fun w : W => ‖w t - x‖) (brownianPathLaw ν x).toMeasure ∧
    (∫ w, ‖w t - x‖ ∂(brownianPathLaw ν x).toMeasure) = spread d ν t := by
  let a := Real.sqrt (brownianVarianceRate ν * t : ℝ≥0)
  have he : Measurable (fun w : W => w t) := (ContinuousPath.continuous_eval t).measurable
  have hc : Continuous (fun z : Vec d => ‖z - x‖) := by fun_prop
  have hm : Measurable (fun z : Vec d => x + a • z) := by fun_prop
  have hi : Integrable (fun z : Vec d => ‖z‖) γ :=
    ((brownianGaussian_memLp_id 1 (by simp)).integrable (by simp)).norm
  have heq : (fun z : Vec d => ‖x + a • z - x‖) = fun z => a * ‖z‖ := by
    funext z
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  constructor
  · change Integrable ((fun z => ‖z - x‖) ∘ (fun w : W => w t)) _
    rw [← integrable_map_measure hc.aestronglyMeasurable he.aemeasurable,
      brownianPathLaw_map_eval_pi, ← brownianHeatSemigroup_apply, brownianHeatSemigroup_apply_map,
      integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable]
    rw [Function.comp_def, heq]
    exact hi.const_mul a
  · rw [← integral_map he.aemeasurable hc.aestronglyMeasurable,
      brownianPathLaw_map_eval_pi, ← brownianHeatSemigroup_apply, brownianHeatSemigroup_apply_map,
      integral_map hm.aemeasurable hc.aestronglyMeasurable, heq, integral_const_mul]
    rfl

/-- The uniform Gaussian Taylor limit on the driving path. The factor two in
the variance cancels the one half in the quadratic term. -/
theorem noise_step (ν : Ioi (0 : ℝ)) (f : Test) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ∀ x : Vec d,
      ‖(∫ w, f (w t) ∂(brownianPathLaw ν x).toMeasure) - f x -
        t.val * (ν.val * euclideanCoordLaplacian f x)‖ ≤ ε * t := by
  let F : C₀(Vec d, ℝ) :=
    ⟨⟨f, f.contDiff.continuous⟩, f.hasCompactSupport.is_zero_at_infty⟩
  let S := (brownianHeat_isFeller (d := d) ν).c0Semigroup
  let u : S.generatorDomain :=
    ⟨F, brownianHeat_mem_generatorDomain ν F f.contDiff f.hasCompactSupport⟩
  have hlim := Metric.tendsto_nhds.mp (S.tendsto_generator' u) ε hε
  filter_upwards [hlim, self_mem_nhdsWithin] with t ht ht0
  intro x
  have ht' : 0 < t.val := NNReal.coe_pos.mpr ht0
  rw [dist_eq_norm] at ht
  have hb := (norm_c0_apply_le _ x).trans ht.le
  change ‖t.val⁻¹ * (S t F x - F x) - S.generator u x‖ ≤ ε at hb
  have hg : S.generator u x = ν.val * euclideanCoordLaplacian f x :=
    brownianHeat_generator_apply ν F f.contDiff f.hasCompactSupport x
  have he : (∫ w, f (w t) ∂(brownianPathLaw ν x).toMeasure) = S t F x := by
    have hm : Measurable (fun w : W => w t) := (ContinuousPath.continuous_eval t).measurable
    rw [← integral_map hm.aemeasurable f.contDiff.continuous.aestronglyMeasurable,
      brownianPathLaw_map_eval_pi, ← brownianHeatSemigroup_apply]
    rfl
  rw [he, ← hg]
  have hid (b c : ℝ) : b - t.val * c = (t.val⁻¹ * b - c) * t.val := by field_simp
  rw [hid, norm_mul, Real.norm_of_nonneg ht'.le]
  exact mul_le_mul_of_nonneg_right hb ht'.le

end

end SpontaneousStochasticity.Deductions.Dynkin
