module

public import SpontaneousStochasticity.Scalar.DomainOrbits
public import SpontaneousStochasticity.Scalar.TimeIntegrals
import SpontaneousStochasticity.Scalar.Variance
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.MetricSpace.Cauchy

/-! # The finite-time viscous energy solution for every real `L²` datum -/

public section

namespace SpontaneousStochasticity.Scalar

open Filter Homogenization MarkovProcess.Semigroup MeasureTheory Set TopologicalSpace
open Interfaces.Energyform Interfaces.Invariance Interfaces.Scalar
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-- The weak equation and energy identity extend from generator-domain data by density. -/
theorem scalar_orbit_energy_cond (h_resolvent : dissResolventStmt)
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (T : ℝ≥0)
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg j nu) S)
    (f : ScalarL2 (Set.univ : Set (Vec d))) :
    ∃ D, isViscousScalarOn hg j nu T f (fun t => S t f) D ∧
      ‖f‖ ^ 2 - ‖S T f‖ ^ 2 = 2 * nu.1 * (∫ t in (0 : ℝ)..(T : ℝ), ‖D t‖ ^ 2) := by
  obtain ⟨G, hG, _⟩ := scalar_domain_gradient_cond hd hg j nu h_resolvent S hS
  let μ := volume.restrict (Ioo (0 : ℝ) (T : ℝ))
  let Dv (v : S.generatorDomain) (t : ℝ) :=
    G ⟨S t.toNNReal v.1, S.operator_mem_generatorDomain v t.toNNReal⟩
  have hv (v : S.generatorDomain) := scalar_domain_orbits_cond hd hg j nu h_resolvent S hS G hG v T
  have hmem (v : S.generatorDomain) : MemLp (Dv v) 2 μ := (hv v).2.1.2.2.1.1
  let B (v : S.generatorDomain) := (hmem v).toLp (Dv v)
  have hB (v : S.generatorDomain) : (⇑(B v)) =ᵐ[μ] Dv v := (hmem v).coeFn_toLp
  have hnorm (v : S.generatorDomain) : ‖B v‖ ^ 2 = ∫ s in (0 : ℝ)..(T : ℝ), ‖Dv v s‖ ^ 2 := by
    rw [scalar_time_norm_sq T, intervalIntegral.integral_of_le T.coe_nonneg,
      integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le T.coe_nonneg,
      integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hB v |>.mono fun s hs => congrArg (fun z => ‖z‖ ^ 2) hs)
  have henergy (v : S.generatorDomain) :
      ‖v.1‖ ^ 2 - ‖S T v.1‖ ^ 2 = 2 * nu.1 * ‖B v‖ ^ 2 := by
    rw [hnorm]
    exact (hv v).2.2
  have hBsub (v w : S.generatorDomain) : B (v - w) = B v - B w := by
    apply Lp.ext
    filter_upwards [hB (v - w), hB v, hB w, Lp.coeFn_sub (B v) (B w)] with s h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.sub_apply, h₂, h₃]
    have he : (⟨S s.toNNReal (v - w : S.generatorDomain).1,
        S.operator_mem_generatorDomain (v - w) s.toNNReal⟩ : S.generatorDomain) =
        ⟨S s.toNNReal v.1, S.operator_mem_generatorDomain v s.toNNReal⟩ -
          ⟨S s.toNNReal w.1, S.operator_mem_generatorDomain w s.toNNReal⟩ :=
      Subtype.ext (map_sub (S s.toNNReal) v.1 w.1)
    change G _ = G _ - G _
    rw [he, map_sub]
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (S.dense_generatorDomain f)
  let v (n : ℕ) : S.generatorDomain := ⟨u n, hu n⟩
  have hc : CauchySeq (fun n => B (v n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hp : 0 < (2 : ℝ) * nu.1 := mul_pos (by norm_num) nu.2
    have hb : 0 < Real.sqrt (2 * nu.1) * ε := mul_pos (Real.sqrt_pos.2 hp) hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq _ hb
    refine ⟨N, fun m hm n hn => ?_⟩
    have he := henergy (v m - v n)
    rw [hBsub] at he
    have hsq := pow_lt_pow_left₀ (hN m hm n hn) dist_nonneg (by decide : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hp.le, dist_eq_norm] at hsq
    rw [dist_eq_norm]
    have hbound : 2 * nu.1 * ‖B (v m) - B (v n)‖ ^ 2 < 2 * nu.1 * ε ^ 2 := by
      change ‖u m - u n‖ ^ 2 - _ = _ at he
      linarith only [he, hsq, sq_nonneg ‖S T (v m - v n : S.generatorDomain).1‖]
    have := (mul_lt_mul_iff_right₀ hp).mp hbound
    exact lt_of_pow_lt_pow_left₀ 2 hε.le this
  obtain ⟨D, hD⟩ := cauchySeq_tendsto_of_complete hc
  have hval (t : ℝ≥0) : Tendsto (fun n => S t (v n).1) atTop (𝓝 (S t f)) :=
    ((S t).continuous.tendsto f).comp hlim
  have hgrad : isScalarSpatialGradientOn T (fun t => S t f) D := by
    refine ⟨Lp.memLp D, ?_⟩
    obtain ⟨k, hk, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hD).exists_seq_tendsto_ae
    filter_upwards [hAE, ae_all_iff.mpr (fun n => hB (v (k n)))] with s hs hrep
    have hsp := (hval s.toNNReal).comp hk.tendsto_atTop
    have hgsp := ((scalarGradientRestrict (d := d)).continuous.tendsto (D s)).comp hs
    apply (scalar_mem_spatial_graph_iff _ _).mp
    refine (h1GraphClosedSubmodule (U := (Set.univ : Set (Vec d)))).isClosed.mem_of_tendsto
      (hsp.prodMk_nhds hgsp) (.of_forall fun n => ?_)
    dsimp only [Function.comp_apply]
    rw [hrep n]
    exact (scalar_mem_spatial_graph_iff _ _).mpr
      (hG ⟨S s.toNNReal (v (k n)).1, S.operator_mem_generatorDomain (v (k n)) s.toNNReal⟩)
  refine ⟨D, ⟨(S.continuous f).continuousOn, S.zero_apply f, hgrad, ?_⟩, ?_⟩
  · intro t ht phi
    let A (x : Vec d) := nu.1 • (1 : Mat d) + anchoredStream hg j x
    have hA : Continuous A := continuous_const.add (Resolvent.killed_anchoredStream_continuous hg j)
    let F := scalarFluxPairing A hA phi
    let Z := indicatorConstLp 2 measurableSet_Ioo (measure_ne_top μ (Ioo (0 : ℝ) t)) (1 : ℝ)
    have he (n : ℕ) : scalarTestPairing phi (S t (v n).1) =
        scalarTestPairing phi (v n).1 - ⟪Z, F.compLpL 2 μ (B (v n))⟫_ℝ := by
      rw [scalar_time_pairing T t ht F _ _ (hB (v n))]
      simp only [scalarTestPairing_apply, F, scalarFluxPairing_apply]
      exact (hv (v n)).2.1.2.2.2 t ht phi
    have hp := ((scalarTestPairing phi).continuous.tendsto (S t f)).comp (hval t)
    have hq := ((scalarTestPairing phi).continuous.tendsto f).comp hlim
    have hflux := (((innerSL ℝ Z).comp (F.compLpL 2 μ)).continuous.tendsto D).comp hD
    have h := tendsto_nhds_unique hp ((hq.sub hflux).congr (fun n => (he n).symm))
    change scalarTestPairing phi (S t f) = scalarTestPairing phi f - ⟪Z, F.compLpL 2 μ D⟫_ℝ at h
    rw [scalar_time_pairing T t ht F D D Filter.EventuallyEq.rfl] at h
    simpa only [scalarTestPairing_apply, F, scalarFluxPairing_apply] using h
  · have hleft := (hlim.norm.pow 2).sub ((hval T).norm.pow 2)
    have hright := (hD.norm.pow 2).const_mul (2 * nu.1)
    rw [← scalar_time_norm_sq T]
    exact tendsto_nhds_unique hleft (hright.congr fun n => (henergy (v n)).symm)

/-- Every viscous path orbit exists in the finite-horizon weak energy class.
Assumes the invariance and resolvent statements. -/
theorem dissipationOrbitsStmt_cond (h_invariance : dissInvarianceIiStmt)
    (h_resolvent : dissResolventStmt) : dissipationOrbitsStmt := by
  intro d hd gamma hg j f T _ nu
  obtain ⟨S, hS, _⟩ := (h_invariance.2 d hd gamma hg).1 j nu
  obtain ⟨D, hD, henergy⟩ := scalar_orbit_energy_cond h_resolvent hd hg j nu T S hS f
  exact ⟨fun t => S t f, D, (hS f).1, hD, henergy⟩

/-- The exact energy loss of any `L²` path orbit. -/
theorem energyIdentityStmt_cond (h_invariance : dissInvarianceIiStmt)
    (h_resolvent : dissResolventStmt) : energyIdentityStmt := by
  intro d hd gamma hg j f T hT nu theta htheta
  obtain ⟨orbit, D, horbit, hweak, henergy⟩ :=
    dissipationOrbitsStmt_cond h_invariance h_resolvent d hd gamma hg j f T hT nu
  rw [scalar_pathOrbit_unique htheta horbit]
  exact ⟨D, hweak.2.2.1, henergy⟩

end SpontaneousStochasticity.Scalar
