module

public import SpontaneousStochasticity.Interfaces.Scalar
public import SpontaneousStochasticity.Statements.Defs.ScalarDissipation
import SpontaneousStochasticity.Scalar.Scalar
import SpontaneousStochasticity.Scalar.SpatialGraph
import SpontaneousStochasticity.Scalar.Uniqueness

/-! # The finite-horizon energy identity for any reversed viscous solution -/

public section

namespace SpontaneousStochasticity.DissipationTheorem

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal

/-- The finite-horizon energy theorem follows from the orbit and uniqueness statements
by applying zero-data uniqueness to the difference of two solutions. -/
theorem dissipation_identity_of_orbits_cond
    (h_orbits : Interfaces.Scalar.dissipationOrbitsStmt)
    (h_uniqueness : Interfaces.Scalar.dissipationUniquenessStmt) :
    Interfaces.Scalar.dissipationIStmt := by
  intro d hd gamma hg j f T hT nu
  obtain ⟨theta, D, horbit, hweak, henergy⟩ := h_orbits d hd gamma hg j f T hT nu
  refine ⟨theta, D, horbit, hweak, ?_, henergy⟩
  intro theta' D' h' t ht
  have hw := Scalar.scalar_weakOn_sub hg j nu T h' hweak
  obtain ⟨_, _, hW⟩ := h_uniqueness d hd gamma hg j T hT nu _ _ hw
  have h := (hW (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩).2.2.2.2
  simpa only [Real.toNNReal_coe, sub_eq_zero] using h

/-- The finite-horizon energy identity transfers from the supplied orbit to
any reversed viscous solution by weak gradient uniqueness. -/
theorem dissipation_scalar_energy_cond (h_energy : Interfaces.Scalar.dissipationIStmt)
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (flow rev : OmegaReg d gamma)
    (hr : rev.1 = ShellField.negateSequence flow.1)
    (nu : {r : ℝ // 0 < r}) (T : ℝ≥0)
    {f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))} {theta} {D : ScalarGradient d}
    (h : IsViscousScalar hg flow nu f theta D) :
    scalarDissipation nu T D = ‖f‖ ^ 2 - ‖theta T‖ ^ 2 := by
  by_cases hT : T = 0
  · subst T
    simp only [scalarDissipation, NNReal.coe_zero, intervalIntegral.integral_same, mul_zero,
      h.2.1, sub_self]
  have hTpos := pos_iff_ne_zero.mpr hT
  have hf := Scalar.scalar_reverse_weakOn hr h hTpos
  obtain ⟨ψ, E, _, hψ, huniq, hsum⟩ := h_energy d hd gamma hg rev f T hTpos nu
  have heq : EqOn theta ψ (Icc 0 T) := huniq theta D.1 hf
  let D' := D.1
  have hgrad : D' =ᵐ[volume.restrict (Ioo (0 : ℝ) (T : ℝ))] E := by
    filter_upwards [hf.2.2.1.2, hψ.2.2.1.2, ae_restrict_mem measurableSet_Ioo]
      with t hD hE ht
    have ht' : t.toNNReal ∈ Icc 0 T := ⟨by positivity, by
      have htc : (t.toNNReal : ℝ) ≤ (T : ℝ) := by
        rw [Real.coe_toNNReal _ (le_of_lt ht.1)]
        exact ht.2.le
      exact_mod_cast htc⟩
    rw [heq ht'] at hD
    exact Scalar.scalar_weak_gradient_unique hD hE
  have hinterval :
      (∫ t in (0 : ℝ)..(T : ℝ), ‖D' t‖ ^ 2) = ∫ t in (0 : ℝ)..(T : ℝ), ‖E t‖ ^ 2 := by
    apply intervalIntegral.integral_congr_ae_restrict
    have hh : (volume : Measure ℝ).restrict (uIoc (0 : ℝ) (T : ℝ)) =
        volume.restrict (Ioo (0 : ℝ) (T : ℝ)) := by
      rw [uIoc_of_le (show (0 : ℝ) ≤ (T : ℝ) from T.property)]
      exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hh]
    exact hgrad.mono fun _ ht => congrArg (fun v => ‖v‖ ^ 2) ht
  change 2 * nu.1 * (∫ t in (0 : ℝ)..(T : ℝ), ‖D' t‖ ^ 2) = _
  rw [hinterval, ← hsum, heq (right_mem_Icc.2 (by positivity))]

end SpontaneousStochasticity.DissipationTheorem
