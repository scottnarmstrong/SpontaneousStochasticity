module

public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylRepresentative
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderReproducing

/-! # Radial averaging of a weakly harmonic function -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory Metric Set
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder

/-- A compactly supported radial unit-mass kernel fixes a weak harmonic
function almost everywhere in the interior where its support balls fit.
The window `W` leaves a positive margin for the smooth representative. -/
theorem radial_weak_harmonic_mollification_ae {d : ℕ} [NeZero d]
    {U V W : Set (Vec d)} (hU : IsOpen U) (hV : MeasurableSet V)
    (hW : MeasurableSet W) (hVW : V ⊆ W)
    {ε ρ : ℝ} (hε : 0 < ε) (hwin : W ⊆ innerRegion U ε)
    (hball : ∀ x ∈ V, ball (toEuc x) ρ ⊆ (toEuc : Vec d → EuclideanSpace ℝ (Fin d)) '' W)
    {u : H1Function U} (hu : IsWeaklyHarmonicOn U u)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Continuous K) (hcs : HasCompactSupport K)
    (hrad : ∀ {a b}, ‖a‖ = ‖b‖ → K a = K b)
    (hsupp : ∀ y, ρ ≤ ‖y‖ → K y = 0) (hmass : ∫ y, K y = 1) :
    (fun x => ∫ y, K (toEuc x - toEuc y) * u.toFun y) =ᵐ[volume.restrict V] u.toFun := by
  obtain ⟨v, hvs, hvh, hvae⟩ := exists_harmonicRepresentative_on hU hu hε hW hwin
  have hcomp : ContDiff ℝ 2 (v ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d)) :=
    (hvs.comp toEuc.symm.contDiff).of_le (by simp)
  have hz (x : Vec d) (hx : x ∈ V) (y : Vec d) (hy : y ∉ W) :
      K (toEuc x - toEuc y) = 0 := by
    apply hsupp
    by_contra! hlt
    have hb : toEuc y ∈ ball (toEuc x) ρ := by
      rwa [mem_ball, dist_comm, dist_eq_norm]
    obtain ⟨p, hp, he⟩ := hball x hx hb
    exact hy (toEuc.injective he ▸ hp)
  have hrep (x : Vec d) (hx : x ∈ V) : (∫ y, K (toEuc x - toEuc y) * v y) = v x := by
    have h := reproducing_of_radial hcomp (hvh.mono (hball x hx)) hK hcs hrad le_rfl hsupp hmass
    have htransport := (measurePreserving_toEuc d).integral_comp (measurableEmbedding_toEuc d)
      (fun y => K (y - toEuc x) * v (toEuc.symm y))
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h htransport
    rw [← htransport] at h
    convert h using 2
    ext y
    rw [hrad (norm_sub_rev _ _)]
  have hident (x : Vec d) (hx : x ∈ V) : (∫ y, K (toEuc x - toEuc y) * u.toFun y) = v x := by
    calc
      _ = ∫ y in W, K (toEuc x - toEuc y) * u.toFun y :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hz x hx y hy, zero_mul]).symm
      _ = ∫ y in W, K (toEuc x - toEuc y) * v y := by
        apply integral_congr_ae
        filter_upwards [hvae] with y hy
        rw [hy]
      _ = ∫ y, K (toEuc x - toEuc y) * v y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hz x hx y hy, zero_mul]
      _ = v x := hrep x hx
  filter_upwards [ae_restrict_mem hV, ae_restrict_of_ae_restrict_of_subset hVW hvae] with x hx hxe
  exact (hident x hx).trans hxe

end SpontaneousStochasticity.Radial
