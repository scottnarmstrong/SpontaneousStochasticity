module

public import SpontaneousStochasticity.PathResults.Interfaces.Laws
public import SpontaneousStochasticity.Chain.Cover
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import SpontaneousStochasticity.Viscous.Data.Freezing
import Algsuperdiff.Section5.Support.VecGauge

/-! # Multiplying the occupancy probabilities at prescribed times -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Chain

open Homogenization Homogenization.Book.Ch02 MarkovProcess MeasureTheory Set PathResults
open Algsuperdiff.Section5.Support
open SpontaneousStochasticity.Chain
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ}

/-- The closed target ball at a prescribed observation time. -/
def ballEvent (y : Vec d) (t : ℝ≥0) : Set (ContinuousPath (Vec d)) :=
  {w | euclideanDist (w t) y ≤ 1/32}

private theorem continuous_dist_center (y : Vec d) : Continuous (fun x => euclideanDist x y) := by
  simp_rw [euclideanDist_eq_norm_sub_ofVec]
  exact ((PiLp.continuous_toLp 2 _).sub continuous_const).norm

theorem ballEvent_past (y : Vec d) {s t : ℝ≥0} (hst : s ≤ t) :
    MeasurableSet[ContinuousPath.canonicalFiltration t] (ballEvent y s) := by
  apply measurableSet_le _ measurable_const
  exact (continuous_dist_center y).measurable.comp
    ((ContinuousPath.measurable_coordinateProcess_canonicalFiltration s).mono
      (ContinuousPath.canonicalFiltration.mono hst) le_rfl)

theorem ballEvent_measurable (y : Vec d) (s : ℝ≥0) : MeasurableSet (ballEvent y s) :=
  (ContinuousPath.canonicalFiltration.le s) _ (ballEvent_past y le_rfl)

/-- All the specified balls up to and including the kth observation. -/
def occupancy (e : Vec d) (h : ℝ≥0) (k : ℕ) : Set (ContinuousPath (Vec d)) :=
  ⋂ i ≤ k, ballEvent (chainCenter e i) (i • h)

private theorem occupancy_past (e : Vec d) (h : ℝ≥0) (k : ℕ) :
    MeasurableSet[ContinuousPath.canonicalFiltration (k • h)] (occupancy e h k) :=
  MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi : i ≤ k =>
    ballEvent_past _ (nsmul_le_nsmul_left (show 0 ≤ h from bot_le) hi)

private theorem occupancy_succ (e : Vec d) (h : ℝ≥0) (k : ℕ) :
    occupancy e h (k+1) = occupancy e h k ∩
      (ContinuousPath.shift (k • h)) ⁻¹' ballEvent (chainCenter e (k+1)) h := by
  ext w
  simp only [occupancy, mem_iInter, mem_inter_iff, mem_preimage, ballEvent,
    mem_ofPred_eq, ContinuousPath.shift_apply]
  constructor
  · intro hh
    exact ⟨fun i hi => hh i (by omega), hh _ le_rfl⟩
  · rintro ⟨hh, hn⟩ i hi
    by_cases he : i = k+1
    · simpa only [he, succ_nsmul] using hn
    · exact hh i (by omega)

/-- On every successful comparison cube the occupancy bound can be applied
at the next deterministic restart. The finite prefix therefore costs p to the N. -/
theorem occupancy_probability (L : Vec d → PathLaw d) (hL : markovFamily L)
    (e : Vec d) (h : ℝ≥0) (p : ℝ≥0∞) (N : ℕ)
    (hstep : ∀ i < N, ∀ x : Vec d, euclideanDist x (chainCenter e i) ≤ 1/32 →
      p ≤ (L x).toMeasure (ballEvent (chainCenter e (i+1)) h)) :
    p^N ≤ (L 0).toMeasure (occupancy e h N) := by
  let μ := (L 0).toMeasure
  have hbase : μ (occupancy e h 0) = 1 := by
    apply le_antisymm prob_le_one
    rw [← hL.2.1 0]
    apply measure_mono
    intro w hw
    simp only [occupancy, mem_iInter, Nat.le_zero]
    intro i hi
    subst i
    simp [ballEvent, chainCenter, show w 0 = 0 from hw]
  induction N with
  | zero => rw [pow_zero, hbase]
  | succ k ih =>
    have hpast := occupancy_past e h k
    have hA := (ContinuousPath.canonicalFiltration.le (k • h)) _ hpast
    let B := ballEvent (chainCenter e (k+1)) h
    have hB : MeasurableSet B := ballEvent_measurable _ _
    have hR := hL.2.2 0 (k • h) (occupancy e h k) hpast
    have hR' := congrArg (fun m : Measure (ContinuousPath (Vec d)) => m B) hR
    rw [Measure.map_apply (ContinuousPath.measurable_shift_fixed _) hB,
      Measure.restrict_apply ((ContinuousPath.measurable_shift_fixed _) hB), inter_comm,
      ← occupancy_succ e h k] at hR'
    have hf : Measurable (fun w : ContinuousPath (Vec d) => (L (w (k • h))).toMeasure) :=
      measurable_subtype_coe.comp (hL.1.comp (ContinuousPath.continuous_eval _).measurable)
    rw [Measure.bind_apply hB hf.aemeasurable] at hR'
    have hlower : p * μ (occupancy e h k) ≤ μ (occupancy e h (k+1)) := by
      change _ ≤ (L 0).toMeasure (occupancy e h (k+1))
      rw [hR']
      rw [← Measure.restrict_apply_univ, ← lintegral_const]
      apply lintegral_mono_ae
      refine (ae_restrict_iff' hA).mpr (ae_of_all _ fun w hw => ?_)
      have hx := (mem_iInter.mp (mem_iInter.mp hw k)) le_rfl
      exact hstep k (Nat.lt_succ_self k) _ hx
    rw [pow_succ, mul_comm]
    exact (mul_le_mul_right (ih (fun i hi => hstep i (by omega))) p).trans hlower

/-- The final ball has the required directional projection, with its radius subtracted. -/
theorem projection (e : Vec d) (he : euclideanNorm e = 1) (N : ℕ) (x : Vec d)
    (hx : euclideanDist x (chainCenter e N) ≤ 1/32) :
    (N : ℝ)/8 - 1/32 ≤ vecDot e x := by
  let y := chainCenter e N
  have hy : vecDot e y = (N : ℝ)/8 := by
    rw [show y = ((N : ℝ)/8) • e from rfl, vecDot_smul_right]
    have h := euclideanNorm_sq e
    rw [he, one_pow] at h
    change 1 = vecDot e e at h
    rw [← h, mul_one]
  have hdot := abs_vecDot_le_vecNorm_mul_vecNorm e (x-y)
  rw [Viscous.viscous_vecNorm_eq_euclideanNorm e, he, one_mul,
    Viscous.viscous_vecNorm_eq_euclideanNorm] at hdot
  have hnorm : euclideanNorm (x-y) ≤ 1/32 := hx
  have hadd : vecDot e x = vecDot e y + vecDot e (x-y) := by
    rw [← vecDot_add_right, add_sub_cancel]
  rw [hadd, hy]
  linarith only [(abs_le.mp (hdot.trans hnorm)).1]

/-- The target at the final time is a closed subset of path space. -/
theorem directional_closed (e : Vec d) (T : ℝ≥0) (b : ℝ) :
    IsClosed {w : ContinuousPath (Vec d) | b ≤ vecDot e (w T)} := by
  apply isClosed_le continuous_const
  change Continuous (fun w : ContinuousPath (Vec d) => ∑ i : Fin d, e i * (w T) i)
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).comp (ContinuousPath.continuous_eval T))

end
end SpontaneousStochasticity.Deductions.Chain
