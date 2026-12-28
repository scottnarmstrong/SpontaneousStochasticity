module

public import SpontaneousStochasticity.Invariance.KilledPairing
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
import SpontaneousStochasticity.Energyform.CubeLimits
import SpontaneousStochasticity.Invariance.Exhaustion
import MarkovProcess.Path.ExitTimeShift
import MarkovProcess.Semigroup.Resolvent
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Discounted path transitions along the triadic exhaustion -/

public section

namespace SpontaneousStochasticity.Energyform

open Homogenization Invariance MarkovProcess MarkovProcess.Semigroup MeasureTheory
open Set TopologicalSpace Filter
open scoped BoundedContinuousFunction ENNReal NNReal Topology

variable {d : ℕ}

private theorem eventually_survives_triadic (w : ContinuousPath (Vec d)) (t : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, (t : ℝ≥0∞) <
      ContinuousPath.exitTime (triadicCube d ⟨n + 1, Nat.succ_pos n⟩) w := by
  have heq : Iic t = Icc 0 t := by ext s; simp
  have hc : IsCompact (w '' Iic t) := heq ▸ isCompact_Icc.image w.continuous
  filter_upwards [eventually_subset_energyform_triadicCube hc] with n hn
  let Q := triadicCube d ⟨n + 1, Nat.succ_pos n⟩
  change (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set (Vec d)) w
  apply lt_of_not_ge
  intro h
  obtain ⟨s, hs⟩ := (ContinuousPath.exitTime_le_iff_mem_hitsSetBy Q Q.isOpen t w).1 h
  exact hs (hn ⟨s, s.property, rfl⟩)

private theorem tendsto_triadic_transition (L : Vec d → PathLaw d) (t : ℝ≥0)
    (f : Vec d →ᵇ ℝ) (x : Vec d) :
    Tendsto (fun n : ℕ =>
      let G := triadicCube d ⟨n + 1, Nat.succ_pos n⟩
      pathTransition L G t f x (integrable_dissipation_path_transition L G t f x)) atTop
      (𝓝 (pathTransition L ⊤ t f x (integrable_dissipation_path_transition L ⊤ t f x))) := by
  rw [diss_path_transition_top]
  let G (n : ℕ) := triadicCube d ⟨n + 1, Nat.succ_pos n⟩
  let A (n : ℕ) := {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (G n) w}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    ContinuousPath.measurableSet_lt_exitTime (G n : Set (Vec d)) (G n).isOpen t
  change Tendsto (fun n => ∫ w in A n, f (w t) ∂(L x).toMeasure) _ _
  simp_rw [← integral_indicator (hA _)]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => ((f.continuous.measurable.comp
      (ContinuousPath.continuous_eval t).measurable).indicator (hA n)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    exact Eventually.of_forall fun w => by
      by_cases hw : w ∈ A n
      · rw [indicator_of_mem hw]
        exact f.norm_coe_le_norm _
      · rw [indicator_of_notMem hw, norm_zero]
        exact norm_nonneg _
  · refine Eventually.of_forall fun w => tendsto_const_nhds.congr' ?_
    exact (eventually_survives_triadic w t).mono
      (fun n hn => (indicator_of_mem (show w ∈ A n from hn) (fun u => f (u t))).symm)

/-- The time Laplace integral of the spatial path transitions at a given
starting point. The top open set gives the whole-space integral. -/
@[expose] noncomputable def energyform_pathLaplace (L : Vec d → PathLaw d) (G : Opens (Vec d))
    (lam : PositiveShift) (f : Vec d →ᵇ ℝ) (x : Vec d) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(lam : ℝ) * t) *
    pathTransition L G t.toNNReal f x (integrable_dissipation_path_transition L G t.toNNReal f x)

theorem measurable_energyform_pathLaplace (L : Vec d → PathLaw d) (hL : Measurable L)
    (G : Opens (Vec d)) (lam : PositiveShift) (f : Vec d →ᵇ ℝ) :
    Measurable (energyform_pathLaplace L G lam f) := by
  have hm : Measurable (fun p : Vec d × ℝ =>
      Real.exp (-(lam : ℝ) * p.2) * pathTransition L G p.2.toNNReal f p.1
        (integrable_dissipation_path_transition L G p.2.toNNReal f p.1)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).measurable.mul
      ((measurable_dissipation_path_transition L hL G f).comp
        ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem norm_energyform_pathLaplace_le (L : Vec d → PathLaw d) (G : Opens (Vec d))
    (lam : PositiveShift) (f : Vec d →ᵇ ℝ) (x : Vec d) :
    ‖energyform_pathLaplace L G lam f x‖ ≤ (lam : ℝ)⁻¹ * ‖f‖ := by
  unfold energyform_pathLaplace
  rw [← StronglyContinuousContractionSemigroup.integral_exp_neg_mul_Ioi_zero lam.property,
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 lam.property).mul_const _)
  exact Eventually.of_forall fun t => by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_dissipation_path_transition_le L G _ f _) (Real.exp_pos _).le

/-- Continuity of the sample paths and the integrable discount give convergence
of the killed Laplace integrals at every spatial starting point. -/
theorem tendsto_energyform_pathLaplace_triadic (L : Vec d → PathLaw d) (hL : Measurable L)
    (lam : PositiveShift) (f : Vec d →ᵇ ℝ) (x : Vec d) :
    Tendsto (fun n : ℕ =>
      (triadicCube d ⟨n + 1, Nat.succ_pos n⟩ : Set (Vec d)).indicator
        (energyform_pathLaplace L (triadicCube d ⟨n + 1, Nat.succ_pos n⟩) lam f) x)
      atTop (𝓝 (energyform_pathLaplace L ⊤ lam f x)) := by
  let G (n : ℕ) := triadicCube d ⟨n + 1, Nat.succ_pos n⟩
  have h : Tendsto (fun n => energyform_pathLaplace L (G n) lam f x) atTop
      (𝓝 (energyform_pathLaplace L ⊤ lam f x)) := by
    unfold energyform_pathLaplace
    refine tendsto_integral_of_dominated_convergence
      (fun t => Real.exp (-(lam : ℝ) * t) * ‖f‖) ?_
      ((exp_neg_integrableOn_Ioi 0 lam.property).mul_const _) ?_ ?_
    · intro n
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        ((measurable_dissipation_path_transition L hL (G n) f).comp
          (measurable_real_toNNReal.prodMk measurable_const))).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun t => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (norm_dissipation_path_transition_le L (G n) _ f _)
        (Real.exp_pos _).le
    · exact Eventually.of_forall fun t =>
        (tendsto_triadic_transition L t.toNNReal f x).const_mul _
  refine h.congr' ?_
  filter_upwards [eventually_subset_energyform_triadicCube (isCompact_singleton (x := x))]
    with n hn
  exact (indicator_of_mem (hn (mem_singleton x)) _).symm

/-- Fubini identifies the whole-space Laplace integral with the expected
discounted occupation along the paths. -/
theorem energyform_pathLaplace_eq_occupation (L : Vec d → PathLaw d)
    (lam : PositiveShift) (f : Vec d →ᵇ ℝ) (x : Vec d) :
    energyform_pathLaplace L ⊤ lam f x =
      ∫ w, (∫ t in Ioi (0 : ℝ), Real.exp (-(lam : ℝ) * t) * f (w t.toNNReal)) ∂(L x).toMeasure := by
  let μ := (L x).toMeasure
  let σ : Measure ℝ := volume.restrict (Ioi 0)
  let W (t : ℝ) := Real.exp (-(lam : ℝ) * t)
  let B (p : ℝ × ContinuousPath (Vec d)) := W p.1 * f (p.2 p.1.toNNReal)
  have hW : Continuous W := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hB : Measurable B := (hW.measurable.comp measurable_fst).mul
    (f.continuous.measurable.comp (ContinuousEval.continuous_eval.measurable.comp
      (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst))))
  have hBI : Integrable B (σ.prod μ) := by
    refine ((exp_neg_integrableOn_Ioi 0 lam.property).mul_prod
      (integrable_const (μ := μ) ‖f‖)).mono' hB.aestronglyMeasurable ?_
    exact Eventually.of_forall fun p => by
      change ‖W p.1 * f (p.2 p.1.toNNReal)‖ ≤ W p.1 * ‖f‖
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (Real.exp_pos _).le
  calc
    _ = ∫ t, ∫ w, B (t, w) ∂μ ∂σ := by
      simp only [energyform_pathLaplace, diss_path_transition_top, B, integral_const_mul, W, μ, σ]
    _ = _ := integral_integral_swap hBI

end SpontaneousStochasticity.Energyform
