module

public import SpontaneousStochasticity.Scalar.Generator
public import SpontaneousStochasticity.Scalar.TestPairing
import SpontaneousStochasticity.Resolvent.Killed.Stream
import MarkovProcess.Semigroup.PositiveShift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The weak equation and energy identity for orbits in the generator domain -/

public section

namespace SpontaneousStochasticity.Scalar

open Filter Homogenization MarkovProcess.Semigroup MeasureTheory Set TopologicalSpace
open Interfaces.Energyform Interfaces.Invariance Interfaces.Scalar
open scoped Distributions InnerProductSpace NNReal Topology

variable {d : ℕ} {gamma : ℝ} (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})

/-- The spatial gradient is a linear map on the domain of the generator. -/
theorem scalar_domain_gradient_cond (h_resolvent : dissResolventStmt)
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg j nu) S) :
    ∃! G : S.generatorDomain →ₗ[ℝ] (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      ∀ v : S.generatorDomain, HasWeakGradientOn Set.univ (⇑v.1) (fun x => WithLp.ofLp (G v x)) := by
  classical
  have hG (v : S.generatorDomain) :
      ∃! D : (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))), HasWeakGradientOn Set.univ (⇑v.1) (fun x => WithLp.ofLp (D x)) := by
    obtain ⟨D, hD, _, _⟩ := dissGenerator_cond h_resolvent d hd gamma hg j nu S hS v
    exact ⟨D, hD, fun _ h => scalar_weak_gradient_unique h hD⟩
  let G (v : S.generatorDomain) := (hG v).exists.choose
  have hgrad (v : S.generatorDomain) := (hG v).exists.choose_spec
  have hgraph (v : S.generatorDomain) := (scalar_mem_spatial_graph_iff v.1 (G v)).mpr (hgrad v)
  let lin : S.generatorDomain →ₗ[ℝ] (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) := {
    toFun := G
    map_add' := fun a b => scalar_weak_gradient_unique (hgrad (a + b)) <| by
      apply (scalar_mem_spatial_graph_iff (a + b).1 (G a + G b)).mp
      rw [map_add]
      exact (h1GraphClosedSubmodule (U := (Set.univ : Set (Vec d)))).toSubmodule.add_mem
        (hgraph a) (hgraph b)
    map_smul' := fun c a => scalar_weak_gradient_unique (hgrad (c • a)) <| by
      apply (scalar_mem_spatial_graph_iff (c • a).1 (c • G a)).mp
      rw [map_smul]
      exact (h1GraphClosedSubmodule (U := (Set.univ : Set (Vec d)))).toSubmodule.smul_mem c (hgraph a) }
  refine ⟨lin, hgrad, ?_⟩
  intro G' hG'
  ext1 v
  exact scalar_weak_gradient_unique (hG' v) (hgrad v)

/-- The generator equations hold for the unique spatial weak gradient. -/
theorem scalar_domain_gradient_energy_cond (h_resolvent : dissResolventStmt)
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg j nu) S)
    (v : S.generatorDomain) (D : (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))))
    (hD : HasWeakGradientOn Set.univ (⇑v.1) (fun x => WithLp.ofLp (D x))) :
    (∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
      (∫ x, S.generator v x * phi x) =
        -(∫ x, vecDot
          (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (WithLp.ofLp (D x)))
          (fun i => fderiv ℝ (⇑phi) x (basisVec i)))) ∧
    ⟪S.generator v, v.1⟫_ℝ = -nu.1 * ‖D‖ ^ 2 := by
  obtain ⟨E, hE, hWeak, hEnergy⟩ := dissGenerator_cond h_resolvent d hd gamma hg j nu S hS v
  rw [scalar_weak_gradient_unique hD hE]
  exact ⟨hWeak, hEnergy⟩

/-- A domain orbit satisfies the weak Cauchy problem and the energy identity on each
finite horizon, with a continuous spatial gradient. -/
theorem scalar_domain_orbits_cond (h_resolvent : dissResolventStmt)
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg j nu) S)
    (G : S.generatorDomain →ₗ[ℝ] (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))))
    (hG : ∀ v : S.generatorDomain, HasWeakGradientOn Set.univ (⇑v.1) (fun x => WithLp.ofLp (G v x)))
    (v : S.generatorDomain) (T : ℝ≥0) :
    let theta := fun t => S t (v : (ScalarL2 (Set.univ : Set (Vec d))))
    let D := fun t : ℝ => G ⟨theta t.toNNReal, S.operator_mem_generatorDomain v t.toNNReal⟩
    Continuous D ∧ isViscousScalarOn hg j nu T v.1 theta D ∧
      ‖v.1‖ ^ 2 - ‖theta T‖ ^ 2 = 2 * nu.1 * (∫ t in (0 : ℝ)..(T : ℝ), ‖D t‖ ^ 2) := by
  let w (t : ℝ≥0) : S.generatorDomain := ⟨S t (v : (ScalarL2 (Set.univ : Set (Vec d)))), S.operator_mem_generatorDomain v t⟩
  let theta (t : ℝ≥0) := (w t).1
  let D (t : ℝ) := G (w t.toNNReal)
  let A (x : Vec d) := nu.1 • (1 : Mat d) + anchoredStream hg j x
  have hA : Continuous A := continuous_const.add (Resolvent.killed_anchoredStream_continuous hg j)
  obtain ⟨hTheta, hGen, hDeriv⟩ := scalar_generator_orbit S v
  change Continuous theta at hTheta
  change Continuous (fun t => S.generator (w t)) at hGen
  have hform (u : S.generatorDomain) :=
    scalar_domain_gradient_energy_cond hd hg j nu h_resolvent S hS u (G u) (hG u)
  have hgradBound (u : S.generatorDomain) : ‖G u‖ ^ 2 ≤ ‖S.generator u‖ * ‖u.1‖ / nu.1 := by
    apply (le_div_iff₀ nu.2).mpr
    rw [show ‖G u‖ ^ 2 * nu.1 = -⟪S.generator u, u.1⟫_ℝ by
      linarith only [(hform u).2]]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hCont : Continuous (fun t => G (w t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun s => ‖S.generator (w s) - S.generator (w t)‖ *
        ‖theta s - theta t‖ / nu.1) (𝓝 t) (𝓝 0) := by
      simpa only [sub_self, norm_zero, zero_mul, zero_div] using
        ((((hGen.continuousAt (x := t)).tendsto.sub (tendsto_const_nhds (x := S.generator (w t)))).norm).mul
          (((hTheta.continuousAt (x := t)).tendsto.sub (tendsto_const_nhds (x := theta t))).norm)).div_const nu.1
    refine tendsto_zero_of_nonneg_sq_le (fun _ => norm_nonneg _) (fun s => ?_) hb
    have hr : (w s - w t).1 = theta s - theta t := rfl
    simpa only [map_sub, hr] using hgradBound (w s - w t)
  have hD : Continuous D := hCont.comp continuous_real_toNNReal
  have hzero : theta 0 = v.1 := S.zero_apply _
  change Continuous D ∧ isViscousScalarOn hg j nu T v.1 theta D ∧ _
  refine ⟨hD, ⟨hTheta.continuousOn, hzero, ⟨?_, .of_forall fun t => hG (w t.toNNReal)⟩, ?_⟩, ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mpr
    exact (hD.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · intro t _ phi
    let test := scalarTestPairing phi
    let flux := scalarFluxPairing A hA phi
    have he (s : ℝ) : test (S.generator (w s.toNNReal)) = -flux (D s) := by
      simpa only [test, flux, scalarTestPairing_apply, scalarFluxPairing_apply] using
        (hform (w s.toNNReal)).1 phi
    have hc : Continuous (fun s : ℝ => test (theta s.toNNReal)) :=
      test.continuous.comp (hTheta.comp continuous_real_toNNReal)
    have hi : IntervalIntegrable (fun s => -flux (D s)) volume 0 (t : ℝ) :=
      (flux.continuous.comp hD).neg.intervalIntegrable _ _
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg hc.continuousOn
      (fun s hs => by
        rw [← he]
        exact test.hasFDerivAt.comp_hasDerivAt s (hDeriv s hs.1)) hi
    rw [intervalIntegral.integral_neg, Real.toNNReal_coe, Real.toNNReal_zero, hzero] at heq
    simp only [test, flux, scalarTestPairing_apply, scalarFluxPairing_apply] at heq
    linarith only [heq]
  · have hc : Continuous (fun s : ℝ => ‖theta s.toNNReal‖ ^ 2) :=
      ((hTheta.comp continuous_real_toNNReal).norm).pow 2
    have hi : IntervalIntegrable (fun s => (-2 * nu.1) * ‖D s‖ ^ 2) volume 0 (T : ℝ) :=
      (continuous_const.mul (hD.norm.pow 2)).intervalIntegrable _ _
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.coe_nonneg hc.continuousOn
      (fun s hs => by
        have hh := (hDeriv s hs.1).norm_sq
        change HasDerivAt (fun r : ℝ => ‖theta r.toNNReal‖ ^ 2)
          (2 * ⟪theta s.toNNReal, S.generator (w s.toNNReal)⟫_ℝ) s at hh
        rw [real_inner_comm, show theta s.toNNReal = (w s.toNNReal).1 from rfl,
          (hform (w s.toNNReal)).2, show 2 * (-nu.1 * ‖D s‖ ^ 2) =
            (-2 * nu.1) * ‖D s‖ ^ 2 by ring] at hh
        exact hh) hi
    rw [intervalIntegral.integral_const_mul, Real.toNNReal_coe, Real.toNNReal_zero, hzero] at heq
    linarith only [heq]

end SpontaneousStochasticity.Scalar
