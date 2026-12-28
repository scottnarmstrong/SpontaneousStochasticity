module

public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryWeakTests

/-!
# Smooth tests with a divergence load

Ported from scottnarmstrong/Superdiffusion@880be9a90376a8fcf233b71d2716d55be46e9b5f:
Algsuperdiff/StochasticProcess/Common/Regularity/Freezing/BoundaryWeakTests.lean.
The original scalar-source testing arguments are applied to a general total
flux, which includes the divergence load.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.Section4.Provider.ExcessDecay

variable {d : ℕ}

/-- The weak equation for a total flux, including a divergence load, is
determined by its compactly supported smooth tests. -/
theorem killed_flux_weak_of_smooth {W : Set (Vec d)} {F : Vec d → Vec d} {g : Vec d → ℝ}
    (hflux : ∀ j, MemLp (fun y => F y j) 2 (volume.restrict W))
    (hg : MemLp g 2 (volume.restrict W))
    (htest : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ W →
      ∫ y in W, vecDot (F y) (euclideanGradient φ y) ∂volume =
        ∫ y in W, g y * φ y ∂volume) :
    ∀ φ : H10Function W, ∫ y in W, vecDot (F y) (φ.toH1Function.grad y) ∂volume =
      ∫ y in W, g y * φ.toH1Function.toFun y ∂volume := by
  intro phi
  have hgradL2 : ∀ (n : ℕ) (j : Fin d),
      MemLp (fun y => euclideanGradient (phi.approx n) y j) 2 (volume.restrict W) :=
    fun n j => memLp_two_fderiv_apply_restrict (phi.approx_smooth n)
      (phi.approx_hasCompactSupport n) j
  have hvalL2 : ∀ n : ℕ, MemLp (phi.approx n) 2 (volume.restrict W) := fun n =>
    memLp_two_of_contDiff_restrict (phi.approx_smooth n) (phi.approx_hasCompactSupport n)
  have hstep : ∀ n : ℕ,
      (∑ j : Fin d, ∫ y in W, euclideanGradient (phi.approx n) y j * F y j ∂volume) =
        ∫ y in W, phi.approx n y * g y ∂volume := by
    intro n
    rw [← integral_vecDot_split_coords F (euclideanGradient (phi.approx n)) hflux
      (hgradL2 n)]
    rw [htest (phi.approx n) (phi.approx_smooth n) (phi.approx_hasCompactSupport n)
      (phi.approx_support_subset n)]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  have hgradConv : ∀ j : Fin d, Tendsto
      (fun n => ∫ y in W, euclideanGradient (phi.approx n) y j * F y j ∂volume)
      atTop (nhds (∫ y in W, phi.toH1Function.grad y j * F y j ∂volume)) := fun j =>
    tendsto_setIntegral_mul_of_tendsto_eLpNormTwo (hflux j) (fun n => hgradL2 n j)
      (phi.toH1Function.gradMemL2 j) (phi.tendsto_approx_grad j)
  have hsumConv : Tendsto
      (fun n => ∑ j : Fin d,
        ∫ y in W, euclideanGradient (phi.approx n) y j * F y j ∂volume) atTop
      (nhds (∑ j : Fin d, ∫ y in W, phi.toH1Function.grad y j * F y j ∂volume)) :=
    tendsto_finsetSum _ fun j _ => hgradConv j
  have hvalConv : Tendsto (fun n => ∫ y in W, phi.approx n y * g y ∂volume) atTop
      (nhds (∫ y in W, phi.toH1Function.toFun y * g y ∂volume)) :=
    tendsto_setIntegral_mul_of_tendsto_eLpNormTwo hg hvalL2 phi.toH1Function.memL2
      phi.tendsto_approx
  have hlimit : (∑ j : Fin d, ∫ y in W, phi.toH1Function.grad y j * F y j ∂volume) =
      ∫ y in W, phi.toH1Function.toFun y * g y ∂volume :=
    tendsto_nhds_unique (hsumConv.congr fun n => hstep n) hvalConv
  have hleft : ∫ y in W, vecDot (F y) (phi.toH1Function.grad y) ∂volume =
      ∫ y in W, phi.toH1Function.toFun y * g y ∂volume := by
    rw [integral_vecDot_split_coords F phi.toH1Function.grad hflux
      phi.toH1Function.gradMemL2]
    exact hlimit
  have hright : ∫ y in W, g y * phi.toH1Function.toFun y ∂volume =
      ∫ y in W, phi.toH1Function.toFun y * g y ∂volume :=
    integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  exact hleft.trans hright.symm

/-- A smooth zero-trace competitor may be tested with its classical gradient. -/
theorem killed_flux_weak_test_smooth {W : Set (Vec d)} (hWopen : IsOpen W)
    [IsFiniteMeasure (volume.restrict W)] {F : Vec d → Vec d} {g : Vec d → ℝ}
    (hu : ∀ φ : H10Function W, ∫ y in W, vecDot (F y) (φ.toH1Function.grad y) ∂volume =
      ∫ y in W, g y * φ.toH1Function.toFun y ∂volume)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hmem : MemH10 W ψ) :
    ∫ y in W, vecDot (F y) (euclideanGradient ψ y) ∂volume =
      ∫ y in W, g y * ψ y ∂volume := by
  obtain ⟨w, hw⟩ := hmem
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hcont : ∀ j : Fin d, Continuous fun y => euclideanGradient ψ y j := fun j =>
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hae : ∀ j : Fin d, (fun y => w.toH1Function.grad y j)
      =ᵐ[volume.restrict W] fun y => euclideanGradient ψ y j := by
    intro j
    refine HasWeakPartialDerivOn.ae_eq (u := ψ) (i := j) hWopen ?_ ?_ ?_ ?_
    · have hI : IntegrableOn (fun y => w.toH1Function.grad y j) W volume :=
        (w.toH1Function.gradMemL2 j).integrable (by norm_num)
      exact hI.locallyIntegrableOn
    · exact (hcont j).locallyIntegrable.locallyIntegrableOn W
    · rw [← hw]
      exact w.toH1Function.hasWeakGradient j
    · exact HasWeakPartialDerivOn.of_contDiff hψ1
  have haeAll : ∀ᵐ y ∂(volume.restrict W),
      ∀ j : Fin d, w.toH1Function.grad y j = euclideanGradient ψ y j :=
    ae_all_iff.2 hae
  have hEq : ∫ y in W, vecDot (F y)
        (euclideanGradient ψ y) ∂volume =
      ∫ y in W, vecDot (F y)
        (w.toH1Function.grad y) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [haeAll] with y hy
    have hvec : euclideanGradient ψ y = w.toH1Function.grad y := by
      funext j
      exact (hy j).symm
    rw [hvec]
  have hmain := hu w
  rw [hEq, hmain, hw]

end SpontaneousStochasticity.Resolvent
