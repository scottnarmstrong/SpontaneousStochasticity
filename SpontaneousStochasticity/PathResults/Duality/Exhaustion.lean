module

public import SpontaneousStochasticity.PathResults.Interfaces.Laws
public import SpontaneousStochasticity.Pathtest.Tests
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Killedlimit.GoodSides
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import MarkovProcess.Path.Exhaustion
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Removing the killing in the occupation pairing

The exit times tend to infinity on every continuous path. The exponential
discount bounds the occupations uniformly in the cube. Compact support in
the starting variable then gives an integrable bound before invariance is known.
-/

public section

namespace SpontaneousStochasticity.PathResults.Duality

open Filter Homogenization Killedlimit MarkovProcess MeasureTheory Pathtest Set Viscous
open scoped BoundedContinuousFunction ENNReal NNReal Topology

variable {d : ℕ}

/-- Dominated convergence for paired observations. The starting tests vanish
off one compact set and the path observations are uniformly bounded. -/
theorem tendsto_pairing {L : Family d} (hL : Measurable L)
    {G : ℕ → Vec d → ℝ} {g : Vec d → ℝ} {K : Set (Vec d)} (hK : IsCompact K)
    (hm : ∀ i, Measurable (G i)) (hs : ∀ i, Function.support (G i) ⊆ K)
    {B : ℝ} (hb : ∀ i x, ‖G i x‖ ≤ B) (hg : ∀ x, Tendsto (fun i => G i x) atTop (𝓝 (g x)))
    {F : ℕ → ContinuousPath (Vec d) → ℝ} {f : ContinuousPath (Vec d) → ℝ}
    (hF : ∀ i, Measurable (F i)) {C : ℝ} (hc : ∀ i w, ‖F i w‖ ≤ C)
    (hf : ∀ w, Tendsto (fun i => F i w) atTop (𝓝 (f w))) :
    Tendsto (fun i => ∫ x, G i x * (∫ w, F i w ∂(L x).toMeasure))
      atTop (𝓝 (∫ x, g x * (∫ w, f w ∂(L x).toMeasure))) := by
  apply tendsto_integral_of_dominated_convergence (K.indicator fun _ => B * C)
  · intro i
    exact ((hm i).stronglyMeasurable.mul
      ((hF i).stronglyMeasurable.integral_kernel
        (κ := Markov.selectedPathKernel L hL))).aestronglyMeasurable
  · exact (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  · intro i
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, norm_mul]
      have hbound : ‖∫ w, F i w ∂(L x).toMeasure‖ ≤ C := by
        simpa only [probReal_univ, mul_one] using
          norm_integral_le_of_norm_le_const (μ := (L x).toMeasure) (ae_of_all _ (hc i))
      exact mul_le_mul (hb i x) hbound (norm_nonneg _) ((norm_nonneg _).trans (hb i x))
    · have hzero : G i x = 0 := Function.notMem_support.mp (mt (@hs i x) hx)
      rw [indicator_of_notMem hx, hzero, zero_mul, norm_zero]
  · refine ae_of_all _ fun x => (hg x).mul ?_
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · exact fun i => (hF i).aestronglyMeasurable
    · exact integrable_const _
    · exact fun i => ae_of_all _ (hc i)
    · exact ae_of_all _ hf

/-- Each compact support fits inside all sufficiently large centered cubes. -/
theorem eventually_subset_cube {K : Set (Vec d)} (hK : IsCompact K) :
    ∀ᶠ i : ℕ in atTop, K ⊆ (triadicCube d i.succPNat : Set (Vec d)) := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)
  filter_upwards [(hp.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop (2 * B)] with i hi
  intro x hx
  change x ∈ openCube 0 ((3 : ℝ) ^ (i + 1))
  rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_zero_right]
  change 2 * B < (3 : ℝ) ^ (i + 1) at hi
  exact (hB x hx).trans_lt (by linarith only [hi])

private theorem cube_exhaustion :
    ContinuousPath.IsOpenExhaustion (fun i : ℕ => (triadicCube d i.succPNat : Set (Vec d))) := by
  refine ⟨fun i => (triadicCube d i.succPNat).isOpen, ?_, ?_⟩
  · intro i j hij
    change openCube (0 : Vec d) ((3 : ℝ) ^ (i + 1)) ⊆ openCube 0 ((3 : ℝ) ^ (j + 1))
    rw [Classical.openCube_eq_supBall _ (by positivity),
      Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hij)) (by norm_num))
  · apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := (eventually_subset_cube (isCompact_singleton (x := x))).exists
    exact mem_iUnion.mpr ⟨i, hi (mem_singleton x)⟩

private theorem occupation_univ (a : ℝ) (f : Vec d →ᵇ ℝ) (w : ContinuousPath (Vec d)) :
    occupationIntegral univ a f w = pathTest (fun _ : Fin 1 => a) (fun _ => f) w := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hp : MeasurePreserving e volume volume := volume_preserving_piUnique _
  have he (r : Fin 1 → ℝ) : e r = r 0 := rfl
  have hpre : e ⁻¹' Ici (0 : ℝ) = Ici 0 := by
    ext x
    change 0 ≤ x 0 ↔ ∀ i, 0 ≤ x i
    exact ⟨fun hx i => by rw [Subsingleton.elim i 0]; exact hx, fun hx => hx 0⟩
  have htime := hp.setIntegral_preimage_emb e.measurableEmbedding
    (fun r : ℝ => Real.exp (-a * r) * f (w r.toNNReal)) (Ici 0)
  rw [hpre] at htime
  have htop : ContinuousPath.exitTime univ w = ⊤ :=
    (ContinuousPath.exitTime_eq_top_iff _ _).mpr (fun _ => mem_univ _)
  have hset : {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal r < ContinuousPath.exitTime univ w} = Ici 0 := by
    ext r
    simp only [mem_ofPred_eq, htop, ENNReal.ofReal_lt_top, and_true, mem_Ici]
  rw [occupationIntegral, hset, ← htime]
  simp [pathTest, pathTestWeight, pathTestProduct, pathTestTime, he, neg_mul]

/-- At each positive discount the killed pairings converge to the whole-space
Laplace pairing against the same starting test. -/
theorem tendsto_occupation_pairing {L : Family d} (hL : Measurable L)
    {a : ℝ} (ha : 0 < a) (f g : Vec d →ᵇ ℝ) (hg : HasCompactSupport g) :
    Tendsto (fun i : ℕ => let Q := (triadicCube d i.succPNat : Set (Vec d))
      ∫ x in Q, g x * (∫ w, occupationIntegral Q a f w ∂(L x).toMeasure))
      atTop (𝓝 (∫ x, g x * (∫ w, pathTest (fun _ : Fin 1 => a)
        (fun _ => f) w ∂(L x).toMeasure))) := by
  let Q (i : ℕ) := (triadicCube d i.succPNat : Set (Vec d))
  have ht (w : ContinuousPath (Vec d)) :
      Tendsto (fun i => occupationIntegral (Q i) a f w) atTop
        (𝓝 (pathTest (fun _ : Fin 1 => a) (fun _ => f) w)) := by
    rw [← occupation_univ]
    apply killedlimit_occupation_tendsto tendsto_const_nhds _ ha
    rw [(ContinuousPath.exitTime_eq_top_iff _ _).mpr (fun _ => mem_univ _)]
    exact cube_exhaustion.tendsto_exitTime_atTop w
  have hlim := tendsto_pairing hL (G := fun _ => ⇑g) (g := ⇑g) hg.isCompact
    (fun _ => g.continuous.measurable) (fun _ => subset_tsupport _)
    (fun _ => g.norm_coe_le_norm) (fun _ => tendsto_const_nhds)
    (F := fun i => occupationIntegral (Q i) a f)
    (fun i => killedlimit_measurable_occupation (Q i) (triadicCube d i.succPNat).isOpen a f)
    (fun i => killedlimit_norm_occupation_le (Q i) ha f) ht
  apply hlim.congr'
  filter_upwards [eventually_subset_cube hg] with i hi
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : g x = 0 := by_contra fun h => hx (hi (subset_tsupport _ h))
  rw [hz, zero_mul]

end SpontaneousStochasticity.PathResults.Duality
