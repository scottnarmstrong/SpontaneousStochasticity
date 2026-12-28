module

public import SpontaneousStochasticity.ABKHomogenization.UpperShellSize
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
import SpontaneousStochasticity.ABKHomogenization.UpperShellMoments
import SpontaneousStochasticity.Model.OmegaReg.Properties
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # The measurable upper-shell moment on the full sample space -/

public section

namespace SpontaneousStochasticity.Bilinear

open ABKHomogenization MeasureTheory
open scoped ENNReal

/-- The upper-shell size divided by the cutoff diffusivity on the
common regularity event, extended by zero to the sample space. -/
@[expose] noncomputable def bilinear_shell_factor {d : ℕ} {γ : ℝ}
    (n : ℤ) (z : Homogenization.Vec d) (σ : ℝ) (j : ShellSequence d) : ℝ≥0∞ :=
  open Classical in
    if hj : j ∈ OmegaReg d γ then upperShellSize ⟨j, hj⟩ n z * ENNReal.ofReal σ⁻¹ else 0

/-- Transport the normalized upper-shell moment from the regularity subtype to the full
shell space. -/
theorem bilinear_shell_factor_moment (d : ℕ) (cstar : ℝ) (hcs : 0 < cstar) :
    ∃ (gamma0 C : ℝ), 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (n : ℤ) (z : Homogenization.Vec d) (ν : {v : ℝ // 0 < v}) (p : ℝ), 1 ≤ p →
          let H := bilinear_shell_factor (γ := γ) n z (effectiveDiffusivity P hP n ν)
          Measurable H ∧
            (∫⁻ j, H j ^ p ∂P.toMeasure) ≤ ENNReal.ofReal ((C * Real.sqrt (p * γ)) ^ p) := by
  classical
  obtain ⟨gamma0, C, hg0, hgcap, hC, h⟩ := upperShellSize_normalized_moment d cstar hcs
  refine ⟨gamma0, C, hg0, hgcap, hC, ?_⟩
  intro γ hγ hsmall P hP n z ν p hp H
  have hγ' : γ < 1 := (hsmall.trans hgcap).trans_lt (by norm_num)
  have hΩ := (Model.omegaReg_properties P hP).1
  have hfull := (mem_ae_iff_prob_eq_one hΩ).2 (Model.omegaReg_properties P hP).2.1
  refine ⟨Measurable.dite ((upperShellSize_measurable hγ' n z).mul measurable_const)
    measurable_const hΩ, ?_⟩
  have hm := h γ hγ hsmall P hP n z ν p hp
  have hrestrict : P.toMeasure.restrict (OmegaReg d γ) = P.toMeasure :=
    Measure.restrict_eq_self_of_ae_mem hfull
  rw [← hrestrict, ← lintegral_subtype_comap hΩ (fun j => H j ^ p)]
  have hH (j : OmegaReg d γ) : H j.1 =
      upperShellSize j n z * ENNReal.ofReal (effectiveDiffusivity P hP n ν : ℝ)⁻¹ := by
    simp only [H, bilinear_shell_factor, dite_eq_left j.property]
  simp_rw [hH]
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hb := ENNReal.rpow_le_rpow hm hp₀.le
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp₀.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀.le] at hb
  exact hb

end SpontaneousStochasticity.Bilinear
