module

public import SpontaneousStochasticity.Deductions.Occupation.Recovery
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.PathResults.StoppedLimit.Potentials
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import SpontaneousStochasticity.Stopped.Occupation
import Mathlib.Topology.Algebra.Indicator

/-! # Smooth identification at one starting point -/

public section

namespace SpontaneousStochasticity.Deductions.Occupation

open SpontaneousStochasticity.PathResults SpontaneousStochasticity.PathResults.StoppedLimit
open Filter Homogenization MarkovProcess MeasureTheory Set TopologicalSpace Viscous
open scoped Distributions Topology NNReal ENNReal

noncomputable section

variable {d : ℕ} {Q : Opens (Vec d)} {a : ℝ}

private theorem occupation_bound (L : Family d) (ha : 0 < a) {f : 𝓓(Q, ℝ)}
    {c : ℝ} (hf : ∀ y, ‖f y‖ ≤ c) (x : Vec d) : ‖occupation L Q a f x‖ ≤ c * a⁻¹ := by
  have hb : ∀ w : ContinuousPath (Vec d), ‖occupationIntegral (Q : Set (Vec d)) a (⇑f) w‖ ≤ c * a⁻¹ :=
    Stopped.norm_occupationIntegral_stopped_le ha ((norm_nonneg _).trans (hf 0)) hf
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one, occupation] using
    norm_integral_le_of_norm_le_const (ae_of_all (L x).toMeasure hb)

private theorem continuous_occupation {L : Family d} (hL : markovFamily L)
    {f : 𝓓(Q, ℝ)} (hc : ContinuousOn (occupation L Q a f) (closure (Q : Set (Vec d)))) :
    Continuous (occupation L Q a f) := by
  have he : (Q : Set (Vec d)).indicator (occupation L Q a f) = occupation L Q a f := by
    ext y
    by_cases hy : y ∈ (Q : Set (Vec d))
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy, occupation_zero hL a f y hy]
  rw [← he]
  refine continuous_indicator (fun y hy => occupation_zero hL a f y ?_) hc
  rw [Q.isOpen.frontier_eq] at hy
  exact hy.2

/-- Lemma 7.5(iii) for one cube. Only the laws at the specified point
need to converge, and only the smooth occupations need uniform limits. -/
theorem fixed_tests (hocc : occupationMartingaleStmt) (hd : 2 ≤ d)
    {V : ℕ → Family d} (hV : ∀ n, markovFamily (V n))
    {x : Vec d} {μ : PathLaw d} (hν : Tendsto (fun n => V n x) atTop (𝓝 μ))
    (hcube : ∃ (z : Vec d) (r : ℝ), 0 < r ∧ (Q : Set (Vec d)) = openCube z r)
    (ha : 0 < a) (f : 𝓓(Q, ℝ)) (u : Vec d → ℝ)
    (hc : ∀ n, ContinuousOn (occupation (V n) Q a f) (closure (Q : Set (Vec d))))
    (ht : TendstoUniformlyOn (fun n => occupation (V n) Q a f) u atTop
      (closure (Q : Set (Vec d)))) :
    Tendsto (fun n => occupation (V n) Q a f x) atTop
      (𝓝 (∫ w, occupationIntegral Q a (⇑f) w ∂μ.toMeasure)) := by
  let v (n : ℕ) : C(Vec d, ℝ) :=
    ⟨occupation (V n) Q a f, continuous_occupation (hV n) (hc n)⟩
  let g := (Q : Set (Vec d)).indicator u
  have hz (y : Vec d) (hy : y ∉ Q) : g y = 0 := indicator_of_notMem hy _
  have he : EqOn g u (closure (Q : Set (Vec d))) := by
    intro y hy
    by_cases hmem : y ∈ (Q : Set (Vec d))
    · exact indicator_of_mem hmem _
    · rw [hz y hmem]
      exact tendsto_nhds_unique
        (tendsto_const_nhds.congr fun n => (occupation_zero (hV n) a f y hmem).symm)
        (ht.tendsto_at hy)
  have hlim : TendstoUniformly (fun n => ⇑(v n)) g atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with n hn y
    by_cases hy : y ∈ (Q : Set (Vec d))
    · rw [he (subset_closure hy)]
      exact hn y (subset_closure hy)
    · change dist (g y) (occupation (V n) Q a f y) < ε
      rw [hz y hy, occupation_zero (hV n) a f y hy, dist_self]
      exact hε
  obtain ⟨c, hf⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hb (n : ℕ) (y : Vec d) : ‖v n y‖ ≤ c * a⁻¹ := occupation_bound (V n) ha hf y
  have hg : Continuous g := hlim.continuous
    (Eventually.of_forall fun n => (v n).continuous).frequently
  have hu (y : Vec d) := le_of_tendsto (hlim.tendsto_at y).norm
    (Eventually.of_forall fun n => hb n y)
  have heq := smooth_recovery hocc hd hV hν hcube ha f ⟨g, hg⟩ v hz hu
    (fun _ => rfl) hb hlim
  rw [← heq]
  exact hlim.tendsto_at x

/-- Deterministic restart follows from the supplied viscous law. -/
theorem restart {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1/32} {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)}
    {L : Family d} (h : IsViscousPathFamily hg j ν L) : markovFamily L := by
  obtain ⟨K, hM⟩ := h.1
  exact ⟨hM.1, hM.2.2.1, Markov.deterministic_restart_of_isStrongMarkovPathFamily hM⟩

end

end SpontaneousStochasticity.Deductions.Occupation
