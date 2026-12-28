module

public import SpontaneousStochasticity.Smoothrate.ViscousOperator
import SpontaneousStochasticity.Resolvent.Killed.Operator
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-! # Adjoint identification on the signed sample carrier -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Homogenization MeasureTheory Resolvent Set Filter
open DivergenceFormProcess.Form.ZeroTraceSobolev

/-- At positive viscosity the adjoint is the scalar operator for the reversed
stream. This transfers the signed smoothing estimate to the true adjoint. -/
theorem adjoint_smoothrateViscousOperator {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam : Ioi (0 : ℝ)) :
    ContinuousLinearMap.adjoint (smoothrateViscousOperator hg j z r nu lam) =
      smoothrateViscousOperator hg (killedNegateSample j) z r nu lam := by
  let hQ := killed_openCube_domain z r
  let k := anchoredStream hg j
  have hk := killed_anchoredStream_skew hg j
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hQ nu.property hk
    (killed_anchoredStream_continuous hg j).continuousOn
  obtain ⟨B, hEllNeg⟩ := killed_exists_viscous_ellipticity hQ nu.property
    (killed_anchoredStream_skew hg (killedNegateSample j))
    (killed_anchoredStream_continuous hg (killedNegateSample j)).continuousOn
  have hEllT : IsEllipticFieldOn (nu : ℝ) B (openCube z r)
      (fun x => (nu : ℝ) • (1 : Mat d) - k x) := by
    simpa only [k, killed_anchoredStream_negate, sub_eq_add_neg] using hEllNeg
  have hF : smoothrateViscousOperator hg j z r nu lam =
      killedResolventL2 hQ nu.property lam.property.le hEll := by
    ext f : 1
    rw [smoothrateViscousOperator_apply]
    change toL2 (killedResolvent hg j z r nu.property lam.property.le f) =
      toL2 (killedResolventLinear hQ nu.property lam.property.le hEll f)
    congr 1
    exact ((killedResolvent_weak_iff hg j z r nu.property lam.property.le f _).1
      ((killedResolventLinear_weak_iff hQ nu.property lam.property.le hEll f _).2 rfl)).symm
  rw [hF, killedResolventL2_adjoint hQ nu.property lam.property.le (Eventually.of_forall hk) hEll hEllT]
  ext g : 1
  rw [smoothrateViscousOperator_apply]
  change toL2 (killedResolventLinear hQ nu.property lam.property.le hEllT g) =
    toL2 (killedResolvent hg (killedNegateSample j) z r nu.property lam.property.le g)
  congr 1
  exact ((killedResolventLinear_weak_iff hQ nu.property lam.property.le hEllT g _).1
    (killedResolvent_negate_weak hg j z r nu.property lam.property.le g)).symm

end SpontaneousStochasticity.Smoothrate
