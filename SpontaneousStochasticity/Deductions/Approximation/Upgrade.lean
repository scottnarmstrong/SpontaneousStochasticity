module

public import SpontaneousStochasticity.Deductions.Approximation.Representatives
public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.UniformRates.Suprema.Modulus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The uniform convergence step on the closed cube -/

public section

namespace SpontaneousStochasticity.Deductions.Approximation

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Yaglom
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

open DivergenceFormProcess.Form Pairing Resolvent ZeroTraceSobolev UniformRates
open scoped Distributions

variable {Q : Set (Vec d)}

/-- L² convergence and a common boundary Hölder estimate yield uniform
convergence, including the boundary of the cube. -/
theorem uniform_upgrade (hQ : IsOpenBoundedConvexDomain Q)
    {F : ℕ → ScalarL2 Q} {G : ScalarL2 Q} (hL : Tendsto F atTop (𝓝 G))
    {v : ℕ → Vec d → ℝ} {w : Vec d → ℝ} (hv : ∀ n, F n =ᵐ[volume.restrict Q] v n)
    (hw : G =ᵐ[volume.restrict Q] w) (hc : Continuous w)
    {α C : ℝ} (ha : 0 < α) (hC : 0 < C)
    (hmod : ∀ n, ∃ u : C(closure Q, ℝ), (∀ x, u x = v n x.val) ∧
      pairingHolderSeminormOn (closure Q) α (pairingClosedMapExtension u) ≤ ENNReal.ofReal C) :
    TendstoUniformlyOn v w atTop (closure Q) := by
  have hm : TendstoInMeasure (volume.restrict Q) v atTop w :=
    (tendstoInMeasure_of_tendsto_Lp hL).congr hv hw
  have hK := hQ.isBoundedDomain.isBounded.isCompact_closure
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hU
  let t := ε/6
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨r, hr, hr'⟩ := Suprema.common_radius (Q := Q) ⟨x,hx⟩ ha hC ht
  obtain ⟨s, hs, hs'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) t ht
  let E := Metric.ball x (min r s) ∩ Q
  have hE : IsOpen E := Metric.isOpen_ball.inter hQ.isOpen
  have hn : E.Nonempty := (mem_closure_iff.mp hx) _ Metric.isOpen_ball
    (Metric.mem_ball_self (lt_min hr hs))
  have he : 0 < volume.restrict Q E := by
    rw [Measure.restrict_apply hE.measurableSet, inter_eq_left.mpr (show E ⊆ Q from fun _ h => h.2)]
    exact hE.measure_pos volume hn
  have hsmall := (tendstoInMeasure_iff_norm.mp hm t ht).eventually_lt_const he
  have hlocal : ∀ᶠ y in 𝓝[closure Q] x, y ∈ closure Q ∧ dist y x < min r s :=
    (eventually_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (lt_min hr hs)))
  apply mem_map.mpr
  filter_upwards [hsmall.prod_mk hlocal] with p hp
  obtain ⟨hsm, hy, hxy⟩ := hp
  obtain ⟨u, hu, hb⟩ := hmod p.1
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp (fun h => hsm.not_ge (measure_mono h))
  have hnear (y) (hy : y ∈ closure Q) (h : dist y x < min r s) :
      |v p.1 y - v p.1 x| < t ∧ |w y - w x| < t := by
    have h₁ := hr' u hb ⟨y,hy⟩ (h.trans_le (min_le_left _ _))
    rw [hu, hu] at h₁
    exact ⟨h₁, by simpa only [Real.dist_eq] using hs' (h.trans_le (min_le_right _ _))⟩
  change ¬ t ≤ ‖v p.1 z - w z‖ at hz'
  have hz0 : |v p.1 z - w z| < t := by simpa [Real.norm_eq_abs] using hz'
  obtain ⟨h1,h2⟩ := hnear z (subset_closure hz.2) hz.1
  obtain ⟨h3,h4⟩ := hnear p.2 hy hxy
  apply hsub
  rw [Real.dist_eq, abs_lt]
  unfold t at h1 h2 h3 h4 hz0
  constructor <;> linarith only [abs_lt.mp h1, abs_lt.mp h2, abs_lt.mp h3, abs_lt.mp h4, abs_lt.mp hz0]

end SpontaneousStochasticity.Deductions.Approximation
