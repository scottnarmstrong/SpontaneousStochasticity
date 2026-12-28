module

public import SpontaneousStochasticity.Interfaces.Domain
import Mathlib.Topology.MetricSpace.Thickening

/-! # Locality of the commutator on real kernel tests -/

public section

namespace SpontaneousStochasticity.Domain

open Endpoint Filter Function Homogenization Interfaces.Domain MeasureTheory Set
open scoped Distributions SchwartzMap Topology

variable {d : ℕ}

/-- Agreement of the real flux actions on real tests suffices for
cutoff replacement in the commutator integral. -/
theorem domain_commutator_eventually_eq_real_tests {κ κ' : Vec d → Mat d} {u u' χ η η' : Vec d → ℝ}
    {J J' : Fin d → 𝓢'((EuclideanSpace ℝ (Fin d)), ℂ)} {K O : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hχ : support (fun x : (EuclideanSpace ℝ (Fin d)) => χ (WithLp.ofLp x)) ⊆ K)
    (hκ : EqOn (fun x : (EuclideanSpace ℝ (Fin d)) => κ (WithLp.ofLp x)) (fun x => κ' (WithLp.ofLp x)) O)
    (hu : EqOn (fun x : (EuclideanSpace ℝ (Fin d)) => η (WithLp.ofLp x) * u (WithLp.ofLp x))
      (fun x => η' (WithLp.ofLp x) * u' (WithLp.ofLp x)) O)
    (hJ : ∀ i (φ : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)), (∀ x, (starRingEnd ℂ) (φ x) = φ x) →
      tsupport (⇑φ) ⊆ O → (J i φ).re = (J' i φ).re) :
    ∀ᶠ n in atTop, domainCommutatorIntegral κ u χ η J n =
      domainCommutatorIntegral κ' u' χ η' J' n := by
  obtain ⟨δ, hδ, hbuffer⟩ := hK.exists_cthickening_subset_open hO hKO
  have hr : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [hr.eventually_lt_const (half_pos hδ)] with n hn
  unfold domainCommutatorIntegral
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ K
  · have hball : Metric.ball x δ ⊆ O :=
      (Metric.ball_subset_thickening hx δ).trans ((Metric.thickening_subset_cthickening δ K).trans hbuffer)
    have hsm :
        dyadicSmooth n (fun y : (EuclideanSpace ℝ (Fin d)) => η (WithLp.ofLp y) * u (WithLp.ofLp y)) =ᶠ[𝓝 x]
        dyadicSmooth n (fun y : (EuclideanSpace ℝ (Fin d)) => η' (WithLp.ofLp y) * u' (WithLp.ofLp y)) := by
      filter_upwards [Metric.ball_mem_nhds x (half_pos hδ)] with y hy
      have hy' : dist y x < δ / 2 := hy
      exact dyadicSmooth_congr_ball n
        (fun _ hz => hu (hball (Metric.ball_subset_ball' (by linarith only [hn, hy']) hz)))
    have hJx (i : Fin d) : (dyadicSmoothDistribution n (J i) x).re =
        (dyadicSmoothDistribution n (J' i) x).re :=
      hJ i (dyadicMollifierTest n x) (fun y => by rw [dyadicMollifierTest_apply, Complex.conj_ofReal])
        ((closure_minimal ((support_dyadicMollifierTest_subset_ball n x).trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall).trans
            ((Metric.closedBall_subset_ball (by linarith only [hδ, hn])).trans hball))
    simp only [hsm.fderiv_eq, hκ (hKO hx), hJx]
  · have hzero : χ (WithLp.ofLp x) = 0 :=
      notMem_support.mp (fun h => hx (hχ h))
    simp only [hzero, zero_mul]

end SpontaneousStochasticity.Domain
