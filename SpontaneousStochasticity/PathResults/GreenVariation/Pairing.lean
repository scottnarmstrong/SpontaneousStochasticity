module

public import SpontaneousStochasticity.PathResults.GreenVariation.Boundary
import SpontaneousStochasticity.Brown.Dirichlet
import SpontaneousStochasticity.LocalBlock.DirichletSplit
import SpontaneousStochasticity.Perturb.SmoothLoad
import SpontaneousStochasticity.Sharp.Elliptic.Pairing
import SpontaneousStochasticity.Sharp.Elliptic.Comparison
import SpontaneousStochasticity.Viscous.Exist.Representative

/-! # Constant-coefficient inversion and comparison against a Dirichlet Laplacian -/

public section

namespace SpontaneousStochasticity.PathResults.GreenVariation

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set Viscous Sharp Sharp.Elliptic
open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

open ZeroTraceSobolev Resolvent

variable {Q : Set (Vec d)} {r a s : ℝ} {f p : Vec d → ℝ}

theorem scalar_lift {ν : ℝ} {k : CoeffField d} (hp : represents Q ν 0 k f p) :
    ∃ u : H10Function Q, u.toH1Function.toFun =ᵐ[volume.restrict Q] p ∧
      IsScalarForcedWeakSolution (fun x => ν • (1 : Mat d) + k x) Q f u.toH1Function := by
  obtain ⟨u, hu, hw⟩ := hp.2.2
  exact ⟨u, hu, by simpa only [zero_mul, sub_zero] using hw⟩

private theorem solution_class [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (ha : 0 < a) {F : ScalarL2 Q} (hF : F =ᵐ[volume.restrict Q] f)
    (u : H10Function Q)
    (hu : IsScalarForcedWeakSolution (fun _ => a • (1 : Mat d)) Q f u.toH1Function) :
    ofH10Function u = killedResolventLinear hQ ha (le_refl (0 : ℝ))
      (Brown.brownianScalar_elliptic hQ.isOpen.measurableSet ha) F := by
  apply (killedResolventLinear_weak_iff _ _ _ _ _ _).mp
  apply (killed_weak_lift_iff hQ F u).mpr
  simp only [zero_mul, sub_zero]
  refine ⟨Lp.memLp F, fun v => (hu.2 v).trans (integral_congr_ae ?_)⟩
  filter_upwards [hF] with x hx using by rw [hx]

/-- The constant-coefficient Green representative of a Laplacian is the
negative of the original wave divided by the diffusivity. -/
theorem reference [NeZero d] (hr : 0 < r) (ha : 0 < a) (hf : Test (openCube 0 r) f)
    (hp : represents (openCube 0 r) a 0 0 (euclideanCoordLaplacian f) p) :
    EqOn p (fun x => -a⁻¹ * f x) (openCube 0 r) := by
  have hQ := viscousCube_domain (0 : Vec d) r
  obtain ⟨u, hu, hw⟩ := scalar_lift hp
  simp only [Pi.zero_apply, add_zero] at hw
  obtain ⟨v, hv, hvg⟩ := hf.lift hr
  let w := (-a⁻¹) • v
  have hw' : IsScalarForcedWeakSolution (fun _ => a • (1 : Mat d))
      (openCube 0 r) (euclideanCoordLaplacian f) w.toH1Function := by
    refine ⟨hw.1, fun φ => ?_⟩
    have hg (x : Vec d) : matVecMul (a • (1 : Mat d)) (w.toH1Function.grad x) =
        -(euclideanGradient f x) := by
      change matVecMul _ ((-a⁻¹) • v.toH1Function.grad x) = _
      rw [smul_matVecMul, matVecMul_one, smul_smul, mul_neg, mul_inv_cancel₀ ha.ne',
        neg_one_smul, hvg]
    simp_rw [hg, vecDot_neg_left, integral_neg, weak_lap hQ hf.smooth, neg_neg]
  have hm : MemLp (euclideanCoordLaplacian f) 2 (volume.restrict (openCube 0 r)) := hw.1
  have hclass := (solution_class hQ ha hm.coeFn_toLp u hw).trans
    (solution_class hQ ha hm.coeFn_toLp w hw').symm
  have he := congrArg (toL2 (U := openCube 0 r)) hclass
  rw [toL2_ofH10Function, toL2_ofH10Function] at he
  have hae := u.toH1Function.coeFn_toScalarL2
  rw [he] at hae
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ hQ.isOpen hp.1.continuousOn
    (continuous_const.mul hf.smooth.continuous).continuousOn
  refine hu.symm.trans (hae.symm.trans (w.toH1Function.coeFn_toScalarL2.trans ?_))
  exact Filter.Eventually.of_forall fun x => congrArg (fun t => -a⁻¹ * t) (congrFun hv x)

theorem cube_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : Vec d → E} (h : Continuous F) :
    IntegrableOn F (openCube 0 r) :=
  (h.continuousOn.integrableOn_compact
    (viscousCube_domain (0 : Vec d) r).isBoundedDomain.isBounded.isCompact_closure).mono_set
    subset_closure

/-- Testing a divergence load with a Dirichlet wave gives the pairing with its gradient. -/
theorem constant_test (hr : 0 < r) (hs : 0 < s) (hf : Test (openCube 0 r) f)
    (u : H10Function (openCube 0 r)) (g : Vec d → Vec d)
    (hu : IsDivFormWeakSolutionOn (fun _ => s • (1 : Mat d)) (openCube 0 r)
      u.toH1Function g) :
    (∫ x in openCube 0 r, euclideanCoordLaplacian f x * u.toH1Function.toFun x) =
      s⁻¹ * ∫ x in openCube 0 r, vecDot (g x) (euclideanGradient f x) := by
  obtain ⟨v, -, hv⟩ := hf.lift hr
  have h := hu v
  simp only [hv, smul_matVecMul, matVecMul_one, vecDot_smul_left, integral_const_mul] at h
  simp_rw [vecDot_comm (u.toH1Function.grad _)] at h
  rw [weak_lap (viscousCube_domain 0 r) hf.smooth, mul_neg, neg_inj] at h
  rw [← h, inv_mul_cancel_left₀ hs.ne']

/-- The load comparison gives an error bounded by the volume times the
uniform error in the potential. -/
theorem compare_test [NeZero d] {k : CoeffField d} {ν L K : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hf : Test (openCube 0 r) f)
    (hc : loadComparison (openCube 0 r) ν s L k)
    (g : Vec d → Vec d) (hg : Continuous g) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hh : ∀ x ∈ openCube 0 r, ∀ y ∈ openCube 0 r,
      vecNorm (g x - g y) ≤ K * Real.sqrt (vecNorm (x-y)))
    (u : H10Function (openCube 0 r))
    (hu : IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + k x)
      (openCube 0 r) u.toH1Function g) :
    |(∫ x in openCube 0 r, euclideanCoordLaplacian f x * u.toH1Function.toFun x) -
      s⁻¹ * (∫ x in openCube 0 r, vecDot (g x) (euclideanGradient f x))| ≤ L * K * r ^ d := by
  let Q := openCube (0 : Vec d) r
  have hQ := viscousCube_domain (0 : Vec d) r
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  have hgL : MemVectorL2 Q g := (Perturb.perturb_memLp_top_of_continuousOn_closure
    hQ.isOpen.measurableSet hQ.isBoundedDomain.isBounded.isCompact_closure hg.continuousOn).mono_exponent le_top
  obtain ⟨v, hv⟩ := LocalBlock.localBlock_exists_forcedDirichlet hQ hs
    (Brown.brownianScalar_elliptic hQ.isOpen.measurableSet hs) g hgL
  have hae := ae_abs_sub_le_of_weighted_eLpNorm
    (u.toH1Function.memL2.aestronglyMeasurable.sub v.toH1Function.memL2.aestronglyMeasurable)
    zero_lt_one (mul_nonneg hL hK) (by simpa using hc g K hK hh u v hu hv)
  have hlap : MemLp (euclideanCoordLaplacian f) 2 (volume.restrict Q) :=
    (Perturb.perturb_memLp_top_of_continuousOn_closure hQ.isOpen.measurableSet
      hQ.isBoundedDomain.isBounded.isCompact_closure
      (contDiff_euclideanCoordLaplacian hf.smooth).continuous.continuousOn).mono_exponent le_top
  have hi (w : H10Function Q) : IntegrableOn
      (fun x => euclideanCoordLaplacian f x * w.toH1Function.toFun x) Q :=
    hlap.integrable_mul w.toH1Function.memL2
  rw [← constant_test hr hs hf v g hv, ← integral_sub (hi u) (hi v)]
  apply abs_integral_cube_le hr
  filter_upwards [hae, ae_restrict_mem hQ.isOpen.measurableSet] with x hx hxQ
  rw [← mul_sub, abs_mul]
  rw [div_one] at hx
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.laplace x hxQ)).trans hx

end SpontaneousStochasticity.PathResults.GreenVariation
