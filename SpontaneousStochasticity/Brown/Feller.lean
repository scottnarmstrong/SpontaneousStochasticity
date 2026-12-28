module

public import SpontaneousStochasticity.Brown.Heat
public import MarkovProcess.Feller.Semigroup
import MarkovProcess.Trajectory.DynkinMartingale

/-!
# The Feller property of the product heat semigroup

Use one standard Gaussian vector in the representation of every orbit.
Uniform continuity of a function in `C₀` controls changes in the Gaussian
scale on bounded sets, and finite Gaussian mass controls the complement.
-/

public section

namespace SpontaneousStochasticity.Brown

open Homogenization MarkovProcess MarkovProcess.SubMarkovKernelSemigroup
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal ZeroAtInfty

variable {d : ℕ}

private noncomputable abbrev standardVector (d : ℕ) : Measure (Vec d) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 1)

private noncomputable abbrev brownianScale (sigma : Set.Ioi (0 : ℝ)) (t : NNReal) : ℝ :=
  Real.sqrt (brownianVarianceRate sigma * t : NNReal)

private theorem continuous_brownianScale (sigma : Set.Ioi (0 : ℝ)) :
    Continuous (brownianScale sigma) := by
  unfold brownianScale
  fun_prop

theorem brownianHeat_kernelIntegral (sigma : Set.Ioi (0 : ℝ))
    (t : NNReal) (f : C₀(Vec d, ℝ)) (x : Vec d) :
    kernelIntegral (brownianHeatSemigroup d sigma t) f x =
      ∫ z : Vec d, f (x + Real.sqrt (brownianVarianceRate sigma * t : NNReal) • z)
        ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
  rw [kernelIntegral, brownianHeatSemigroup_apply_map]
  exact integral_map (φ := fun z : Vec d => x + brownianScale sigma t • z)
    (by fun_prop) f.continuous.aestronglyMeasurable

private theorem brownianHeat_integrable (f : C₀(Vec d, ℝ)) (x : Vec d) (a : ℝ) :
    Integrable (fun z => f (x + a • z)) (standardVector d) := by
  refine Integrable.of_bound (f.continuous.comp (by fun_prop)).aestronglyMeasurable
    ‖f‖ (Eventually.of_forall fun z => norm_c0_apply_le _ _)

theorem brownianHeat_mapsC0 (sigma : Set.Ioi (0 : ℝ)) :
    (brownianHeatSemigroup d sigma).MapsC0 := by
  intro t f
  let a := brownianScale sigma t
  have he : kernelIntegral (brownianHeatSemigroup d sigma t) f =
      fun x => ∫ z, f (x + a • z) ∂standardVector d :=
    funext (brownianHeat_kernelIntegral sigma t f)
  rw [he]
  change Continuous (fun x => ∫ z, f (x + a • z) ∂standardVector d) ∧
    Tendsto (fun x => ∫ z, f (x + a • z) ∂standardVector d) (cocompact (Vec d)) (𝓝 0)
  constructor
  · exact continuous_of_dominated (F := fun (x z : Vec d) => f (x + a • z))
      (bound := fun _ => ‖f‖)
      (fun x => (brownianHeat_integrable f x a).aestronglyMeasurable)
      (fun _ => Eventually.of_forall fun _ => norm_c0_apply_le _ _)
      (integrable_const _) (Eventually.of_forall fun _ => f.continuous.comp (by fun_prop))
  · have : (cocompact (Vec d)).IsCountablyGenerated := by
      rw [← Metric.cobounded_eq_cocompact]
      have h : (Bornology.cobounded (Vec d)).HasBasis (fun _ : ℕ => True)
          (fun n => (Metric.closedBall (0 : Vec d) (n : ℝ))ᶜ) :=
        (Metric.hasBasis_cobounded_compl_closedBall (0 : Vec d)).to_hasBasis
          (fun r _ => by
            obtain ⟨n, hn⟩ := exists_nat_gt r
            exact ⟨n, trivial, compl_subset_compl.mpr (Metric.closedBall_subset_closedBall hn.le)⟩)
          (fun n _ => ⟨n, trivial, Subset.rfl⟩)
      exact h.isCountablyGenerated
    refine tendsto_iff_seq_tendsto.mpr fun x hx => ?_
    have h := tendsto_integral_of_dominated_convergence
      (μ := standardVector d) (F := fun (n : ℕ) z => f (x n + a • z)) (f := fun _ => (0 : ℝ))
      (fun _ => ‖f‖) (fun n => (brownianHeat_integrable f (x n) a).aestronglyMeasurable)
      (integrable_const _) (fun _ => Eventually.of_forall fun _ => norm_c0_apply_le _ _)
      (Eventually.of_forall fun z =>
        f.zero_at_infty'.comp ((CocompactMapClass.cocompact_tendsto
          (Homeomorph.addRight (a • z)).toCocompactMap).comp hx))
    simpa only [integral_zero, Function.comp_def] using h

private theorem brownian_exists_norm_tail (mu : Measure (Vec d)) [IsFiniteMeasure mu]
    {eps : ℝ} (heps : 0 < eps) : ∃ R : ℝ, 0 < R ∧
      mu.real {z : Vec d | R ≤ ‖z‖} < eps := by
  let S (n : ℕ) := {z : Vec d | (n : ℝ) ≤ ‖z‖}
  have hm (n : ℕ) : NullMeasurableSet (S n) mu :=
    (isClosed_le continuous_const continuous_norm).measurableSet.nullMeasurableSet
  have ha : Antitone S := by
    intro n m h z hz
    change (n : ℝ) ≤ ‖z‖
    exact le_trans (Nat.cast_le.mpr h) hz
  have he : (⋂ n, S n) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact (not_le_of_gt hn) (Set.mem_iInter.mp hz n)
  have ht := tendsto_measure_iInter_atTop hm ha ⟨0, measure_ne_top mu _⟩
  rw [he, measure_empty] at ht
  obtain ⟨n, hn, hn0⟩ :=
    ((ht.eventually_lt_const (ENNReal.ofReal_pos.mpr heps)).and (eventually_gt_atTop 0)).exists
  exact ⟨n, by exact_mod_cast hn0, ENNReal.toReal_lt_of_lt_ofReal hn⟩

private theorem brownianHeat_orbit_continuous (sigma : Set.Ioi (0 : ℝ)) (f : C₀(Vec d, ℝ)) :
    Continuous (fun t => (brownianHeatSemigroup d sigma).c0Operator (brownianHeat_mapsC0 sigma) t f) := by
  let P := brownianHeatSemigroup d sigma
  let mu := standardVector d
  let a := brownianScale sigma
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous f) (eps / 4) (by positivity)
  obtain ⟨R, hR, hTail⟩ := brownian_exists_norm_tail mu
    (eps := eps / (8 * (‖f‖ + 1))) (by positivity)
  let S := {z : Vec d | R ≤ ‖z‖}
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  let bound (z : Vec d) := eps / 4 + 2 * ‖f‖ * S.indicator (fun _ => (1 : ℝ)) z
  have hInd : Integrable (S.indicator (fun _ => (1 : ℝ))) mu :=
    (integrable_indicator_iff hS).mpr (integrableOn_const (measure_ne_top _ _))
  have hInt : Integrable bound mu := (integrable_const _).add (hInd.const_mul _)
  have hIntLe : (∫ z, bound z ∂mu) ≤ eps / 2 := by
    change (∫ z, (eps / 4 + 2 * ‖f‖ * S.indicator (fun _ => (1 : ℝ)) z) ∂mu) ≤ _
    rw [integral_add (integrable_const _) (hInd.const_mul _), integral_const,
      integral_const_mul, integral_indicator_const _ hS, probReal_univ, one_smul]
    have hb : 2 * ‖f‖ * mu.real S ≤ eps / 4 := calc
      _ ≤ 2 * (‖f‖ + 1) * (eps / (8 * (‖f‖ + 1))) :=
        mul_le_mul (by linarith) hTail.le measureReal_nonneg (by positivity)
      _ = _ := by field_simp; ring
    simp only [smul_eq_mul, mul_one]
    linarith only [hb]
  have ha : ∀ᶠ t in 𝓝 s, dist (a t) (a s) < δ / R :=
    Metric.tendsto_nhds.mp (continuous_brownianScale sigma).continuousAt _
      (div_pos hδ hR)
  filter_upwards [ha] with t ht
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (by linarith only [heps] : eps / 2 < eps)
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
  change ‖P.c0Operator (brownianHeat_mapsC0 sigma) t f x -
    P.c0Operator (brownianHeat_mapsC0 sigma) s f x‖ ≤ _
  rw [SubMarkovKernelSemigroup.c0Operator_apply, SubMarkovKernelSemigroup.c0Operator_apply,
    brownianHeat_kernelIntegral, brownianHeat_kernelIntegral,
    ← integral_sub (brownianHeat_integrable f x (a t)) (brownianHeat_integrable f x (a s))]
  refine (norm_integral_le_of_norm_le hInt (Eventually.of_forall fun z => ?_)).trans hIntLe
  change ‖f (x + a t • z) - f (x + a s • z)‖ ≤ bound z
  by_cases hz : z ∈ S
  · have hn := (norm_sub_le _ _).trans (add_le_add (norm_c0_apply_le f (x + a t • z))
      (norm_c0_apply_le f (x + a s • z)))
    simpa only [bound, indicator_of_mem hz, mul_one] using
      hn.trans (show ‖f‖ + ‖f‖ ≤ eps / 4 + 2 * ‖f‖ by linarith only [heps])
  · have hn : ‖z‖ ≤ R := (lt_of_not_ge hz).le
    have hdist : dist (x + a t • z) (x + a s • z) < δ := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, ← dist_eq_norm]
      calc
        _ ≤ dist (a t) (a s) * R := mul_le_mul_of_nonneg_left hn dist_nonneg
        _ < (δ / R) * R := mul_lt_mul_of_pos_right ht hR
        _ = _ := div_mul_cancel₀ _ hR.ne'
    simpa only [bound, indicator_of_notMem hz, mul_zero, add_zero, ← dist_eq_norm] using
      (huc hdist).le

/-- The Brownian heat kernels form a Feller semigroup in every finite dimension. -/
theorem brownianHeat_isFeller (sigma : Set.Ioi (0 : ℝ)) :
    (brownianHeatSemigroup d sigma).IsFellerKernelSemigroup :=
  ⟨brownianHeat_mapsC0 sigma, brownianHeat_orbit_continuous sigma⟩

end SpontaneousStochasticity.Brown
