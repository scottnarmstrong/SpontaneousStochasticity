module

public import SpontaneousStochasticity.Bilinear.UpperShellMoment
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
public import SpontaneousStochasticity.Deductions.Local.Tail
public import SpontaneousStochasticity.Deductions.Local.Pairs
import SpontaneousStochasticity.Bilinear.DepthFactors
import SpontaneousStochasticity.Bilinear.PairFactorMoments
import Mathlib.MeasureTheory.Integral.MeanInequalities
import SpontaneousStochasticity.Model.OmegaReg.Properties
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # The measurable upper-shell moment on the full sample space -/

public section

namespace SpontaneousStochasticity.Deductions.Local

open Bilinear UniformRates BlockExpansion Homogenization Pairing Set
open ABKHomogenization MeasureTheory
open scoped ENNReal

/-- Transport the normalized upper-shell moment
from the regularity subtype to the full shell space for Proposition 2.5. -/
private theorem shell_factor_moment (shell : shellMomentsStmt) (size : Scaling)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcs : 0 < cstar) :
    ∃ (gamma0 C : ℝ), 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (n : ℤ) (z : Homogenization.Vec d) (ν : {v : ℝ // 0 < v}) (p : ℝ), 1 ≤ p →
          let H := bilinear_shell_factor (γ := γ) n z (effectiveDiffusivity P hP n ν)
          Measurable H ∧
            (∫⁻ j, H j ^ p ∂P.toMeasure) ≤ ENNReal.ofReal ((C * Real.sqrt (p * γ)) ^ p) := by
  classical
  obtain ⟨gamma0, C, hg0, hgcap, hC, h⟩ := shellBound shell size d hd cstar hcs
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

/-- Sum the upper-shell and depth moments against the fourth moment of
the cell score, using the exponents in Proposition 2.5. -/
theorem amplifier (pair : pairingStmt) (reg : Regularity) (shell : shellMomentsStmt)
    (size : Scaling) (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcs : 0 < cstar) :
    let Creg := regularityConstant d cstar hcs
    ∃ (gamma0 C : ℝ), 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ gamma0 →
        let β := Creg * Real.sqrt γ
        β < 1 / 2 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (n : ℤ) (z : Vec d) (ν : {v : ℝ // 0 < v}) (X : ShellSequence d → ℕ),
          Measurable X →
          (∀ l : ℕ, P.toMeasure {j | l ≤ X j} ≤
            ENNReal.ofReal (Creg * Real.exp (-Creg * ((l : ℝ) - Creg)))) →
          let s := (effectiveDiffusivity P hP n ν : ℝ)
          let H := bilinear_shell_factor (γ := γ) n z s
          let Z (j : ShellSequence d) := ENNReal.ofReal ((3 : ℝ) ^ (β * (X j : ℝ)))
          let Y (j : ShellSequence d) := localPairingRandomScore hP Creg n ν z j * ((1 + H j) * Z j) ^ 2
          Measurable Y ∧
            (∫⁻ j, Y j ∂P.toMeasure) ≤ localPairingFourthMoment hP Creg n ν * ENNReal.ofReal C := by
  intro Creg
  have hr := reg d cstar hcs
  obtain ⟨_, gP, _, hgP, _, _, hpair⟩ := pair d cstar hcs hd Creg hr
  obtain ⟨_, _, _, _, _, h₁, _⟩ := hr
  have hCreg := zero_lt_one.trans_le h₁
  obtain ⟨gH, CH, hgH, hgHcap, hCH, hH⟩ := shell_factor_moment shell size d hd cstar hcs
  let p : ℝ := 16 / 3
  let t := (2 * p * Real.log 3)⁻¹
  have hp : 0 < p := by norm_num [p]
  have ht : 0 < t := by dsimp only [t]; positivity
  let gamma0 := min gH (min gP (t ^ 2))
  let A := (CH * Real.sqrt p) ^ p
  let B := Creg * Real.exp (Creg ^ 2) / (1 - Real.exp (-Creg / 2))
  let C := ((2 : ℝ) ^ p * (1 + A) * B) ^ (3 / 8 : ℝ)
  have hB : 0 < B := by
    dsimp only [B]
    apply div_pos (by positivity)
    exact sub_pos.mpr (Real.exp_lt_one_iff.2 (by linarith only [hCreg]))
  refine ⟨gamma0, C, lt_min hgH (lt_min hgP (sq_pos_of_pos ht)),
    (min_le_left _ _).trans hgHcap, by dsimp only [C, A]; positivity, ?_⟩
  intro γ hγ hsmall β _ P hP n z ν X hXm htail s H Z Y
  have hsmallH := hsmall.trans (min_le_left gH _)
  have hγ₁ : γ ≤ 1 := (hsmallH.trans hgHcap).trans (by norm_num)
  have hp₁ : 1 ≤ p := by norm_num [p]
  obtain ⟨hHm, hHmmt⟩ := hH γ hγ hsmallH P hP n z ν p hp₁
  have hHmmt' : (∫⁻ j, H j ^ p ∂P.toMeasure) ≤ ENNReal.ofReal A := by
    refine hHmmt.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hp.le))
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_of_le_one_right hp.le hγ₁)) hCH.le
  have hZm : Measurable Z :=
    (Measurable.of_discrete
      (f := fun m : ℕ => ENNReal.ofReal ((3 : ℝ) ^ (β * (m : ℝ))))).comp hXm
  have hZsmall : p * β * Real.log 3 ≤ Creg / 2 := by
    have h := Real.sqrt_le_sqrt (hsmall.trans ((min_le_right gH _).trans (min_le_right gP (t ^ 2))))
    rw [Real.sqrt_sq ht.le] at h
    change p * (Creg * Real.sqrt γ) * Real.log 3 ≤ Creg / 2
    calc
      _ = (p * Creg * Real.log 3) * Real.sqrt γ := by ring
      _ ≤ (p * Creg * Real.log 3) * t := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by dsimp only [t]; field_simp
  have hZmmt := bilinear_depth_rpow_moment hXm hCreg hp.le hZsmall htail
  obtain ⟨hm, _, htranslate, _⟩ := hpair γ hγ
    (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))) P hP n ν z
  have hR : Measurable (localPairingRandomScore hP Creg n ν z) :=
    hm.mono (Shell.restrictionSigma_le_ambient (Iic n) _) le_rfl
  have hmult : Measurable (fun j => ((1 + H j) * Z j) ^ (2 : ℕ)) :=
    ((measurable_const.add hHm).mul hZm).pow_const _
  refine ⟨hR.mul hmult, ?_⟩
  have hpq : (4 : ℝ).HolderConjugate (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hscore := ENNReal.lintegral_mul_le_Lp_mul_Lq P.toMeasure hpq hR.aemeasurable hmult.aemeasurable
  rw [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num] at hscore
  have hpow (x : ℝ≥0∞) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := ENNReal.rpow_natCast x 4
  simp_rw [hpow] at hscore
  rw [htranslate] at hscore
  refine hscore.trans ?_
  apply mul_le_mul_right ?_ _
  refine (bilinear_pair_factor_moment hHm hZm).trans ?_
  change (((2 : ℝ≥0∞) ^ p * (1 + ∫⁻ j, H j ^ p ∂P.toMeasure)) *
    (∫⁻ j, Z j ^ p ∂P.toMeasure)) ^ (3 / 8 : ℝ) ≤ ENNReal.ofReal C
  refine (ENNReal.rpow_le_rpow (mul_le_mul'
    (mul_le_mul_right (add_le_add le_rfl hHmmt') _) hZmmt) (by norm_num)).trans_eq ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]

end SpontaneousStochasticity.Deductions.Local
