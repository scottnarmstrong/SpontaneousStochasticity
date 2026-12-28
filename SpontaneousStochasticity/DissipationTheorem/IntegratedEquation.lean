module

public import SpontaneousStochasticity.Statements.Defs.IsViscousScalar
import SpontaneousStochasticity.Scalar.TimeIntegrals
import SpontaneousStochasticity.Viscous.Data.Series
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The weak equation for the time integral of the viscous scalar -/

public section

namespace SpontaneousStochasticity.DissipationTheorem

open Filter Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal

private theorem dissipation_time_weakGradient {d : ℕ}
    {theta : ℝ≥0 → Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))}
    (D : ScalarGradient d) (s : ℝ≥0)
    (hθ : IntervalIntegrable (fun t : ℝ => theta t.toNNReal) volume 0 (s : ℝ))
    (hD : IntervalIntegrable D.1 volume 0 (s : ℝ))
    (hgrad : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      HasWeakGradientOn univ (⇑(theta t.toNNReal)) (fun x => WithLp.ofLp (D.1 t x))) :
    HasWeakGradientOn univ
      (⇑(∫ t in (0 : ℝ)..(s : ℝ), theta t.toNNReal))
      (fun x => WithLp.ofLp ((∫ t in (0 : ℝ)..(s : ℝ), D.1 t) x)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (s : ℝ))
  let G (t : ℝ) := Scalar.scalarGradientRestrict (D.1 t)
  let F (t : ℝ) := (theta t.toNNReal, G t)
  have hD' : Integrable D.1 μ := hD.1
  have hθ' : Integrable (fun t : ℝ => theta t.toNNReal) μ := hθ.1
  have hG : Integrable G μ :=
    (Scalar.scalarGradientRestrict.toContinuousLinearEquiv.toContinuousLinearMap).integrable_comp hD'
  have hF : Integrable F μ := hθ'.prodMk hG
  have h_eq : (∫ t, F t ∂μ) =
      ((∫ t in (0 : ℝ)..(s : ℝ), theta t.toNNReal),
        Scalar.scalarGradientRestrict (∫ t in (0 : ℝ)..(s : ℝ), D.1 t)) := by
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (s : ℝ) from s.property),
      intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (s : ℝ) from s.property)]
    unfold F
    rw [integral_pair hθ' hG]
    exact congrArg (fun w => (_, w))
      (Scalar.scalarGradientRestrict.toLinearIsometry.integral_comp_comm D.1)
  apply (Scalar.scalar_mem_spatial_graph_iff _ _).mp
  rw [← h_eq, mem_h1GraphClosedSubmodule_iff]
  intro i φ
  rw [← (h1WeakConstraintCLM i φ).integral_comp_comm hF]
  have hsub : Ioc (0 : ℝ) (s : ℝ) ⊆ Ioi 0 := fun _ hx => hx.1
  have hmem : ∀ᵐ t ∂μ, F t ∈ h1GraphClosedSubmodule (U := (univ : Set (Vec d))) :=
    (ae_restrict_of_ae_restrict_of_subset hsub hgrad).mono
      (fun t ht => (Scalar.scalar_mem_spatial_graph_iff (theta t.toNNReal) (D.1 t)).mpr ht)
  exact integral_eq_zero_of_ae (hmem.mono fun t ht => ((mem_h1GraphClosedSubmodule_iff (F t)).mp ht) i φ)

/-- The time-integrated scalar has the time-integrated gradient and solves
the elliptic equation with load equal to initial minus retained scalar. -/
theorem dissipation_integrated_equation {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (flow : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) (s : ℝ≥0) (hs : 0 < s)
    {f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))} {theta} {D : ScalarGradient d}
    (h : IsViscousScalar hg flow nu f theta D) :
    let v := ∫ t in (0 : ℝ)..(s : ℝ), theta t.toNNReal
    let W := ∫ t in (0 : ℝ)..(s : ℝ), D.1 t
    HasWeakGradientOn univ (⇑v) (fun x => WithLp.ofLp (W x)) ∧
    ∀ φ : 𝓓((⊤ : Opens (Vec d)), ℝ),
      (∫ x, vecDot (matVecMul (nu.1 • (1 : Mat d) - anchoredStream hg flow x)
        (WithLp.ofLp (W x))) (fun i => fderiv ℝ (⇑φ) x (basisVec i))) =
      (∫ x, f x * φ x) - ∫ x, theta s x * φ x := by
  intro v W
  have hθ : IntervalIntegrable (fun t : ℝ => theta t.toNNReal) volume 0 (s : ℝ) :=
    (h.1.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hD := Scalar.scalar_gradient_intervalIntegrable le_rfl (D.2 s hs)
  refine ⟨dissipation_time_weakGradient D s hθ hD h.2.2.1, ?_⟩
  intro φ
  let a (x : Vec d) := nu.1 • (1 : Mat d) - anchoredStream hg flow x
  have ha : Continuous a := continuous_const.sub (Viscous.anchoredStream_continuous hg flow)
  have hpair := (Scalar.scalarFluxPairing a ha φ).intervalIntegral_comp_comm hD
  simp only [Scalar.scalarFluxPairing_apply] at hpair
  exact hpair.symm.trans (by linarith only [h.2.2.2 s φ])

end SpontaneousStochasticity.DissipationTheorem
