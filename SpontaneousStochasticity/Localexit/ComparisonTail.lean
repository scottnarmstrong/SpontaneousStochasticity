module

public import SpontaneousStochasticity.Localexit.LowShellEvent
public import SpontaneousStochasticity.CoarseObservables.Model
import Algsuperdiff.Frozen.Section4.S5ErrorMomentBound
import Algsuperdiff.Frozen.Section4.S5RegularityMomentBoundV2
import Algsuperdiff.Section5.Provider.SiteTailsV2

/-! # The complement probability of the local low-shell comparison event -/

public section

namespace SpontaneousStochasticity.Localexit

open Algsuperdiff.Section3 Algsuperdiff.Section5.Provider Algsuperdiff.Section5.Support
open Homogenization MeasureTheory SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

variable {d : ℕ}

private theorem measureReal_compl_localexitLowShellEvent (M : ABKModel d)
    (Creg : ℝ) (y : Vec d) (eps : ℝ) :
    M.P.toMeasure.real (localexitLowShellEvent M Creg y eps)ᶜ =
      (Cutoff.cutoffSampleLaw M).toMeasure.real (goodCubeEvent M Creg 0 y eps)ᶜ := by
  have hm := (Shell.restrictionSigma_le_ambient _ _) _
    (measurableSet_localexitLowShellEvent M Creg y eps)
  rw [Measure.real, Measure.real, ← Cutoff.map_cutoffSampleLaw_val M,
    Measure.map_apply measurable_subtype_coe hm.compl]
  congr 2
  ext omega
  exact not_congr (mem_localexitLowShellEvent_iff M Creg y eps omega)

private theorem localexit_absorbs_two {p : ℝ} (hp : Real.log 3 ≤ p / 2) :
    2 * Real.exp (-p) ≤ Real.exp (-(p / 2)) := by
  have h : (2 : ℝ) ≤ Real.exp (p / 2) := calc
    (2 : ℝ) ≤ 3 := by norm_num
    _ = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
    _ ≤ _ := Real.exp_le_exp.mpr hp
  calc
    2 * Real.exp (-p) ≤ Real.exp (p / 2) * Real.exp (-p) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The complement bound for the low-shell comparison event, with the
paper's (\Lambda=1+|\log\gamma|). -/
theorem localexitLowShellEvent_tail (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma₀ c C Creg : ℝ, 0 < gamma₀ ∧ 0 < c ∧ 0 < C ∧ 0 < Creg ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P), gamma ≤ gamma₀ →
        ∀ (nu : {v : ℝ // 0 < v}) (y : Vec d) (eps : ℝ),
          C * Real.sqrt gamma * Real.rpow (1 + |Real.log gamma|) (7 / 2) ≤ eps →
          eps ≤ 1 / 4 →
          P.toMeasure.real (localexitLowShellEvent (cutoffABKModel P hP nu) Creg y eps)ᶜ ≤
            Real.exp (-(c * eps ^ 2 * gamma⁻¹ * (1 + |Real.log gamma|) ^ (-6 : ℤ))) := by
  obtain ⟨gammaE, CE, hgammaE, hCE, hError⟩ :=
    Algsuperdiff.Frozen.Section4.s5_error_moment_bound d cstar hcstar
  obtain ⟨gammaR, creg, Creg, hgammaR, hcreg, hCreg, hReg⟩ :=
    Algsuperdiff.Frozen.Section4.s5_regularity_moment_bound_v2 d cstar hcstar
  let c := siteTailConstV2 CE creg 1
  let C := siteEpsLowerConstV2 d c 1 0 CE
  have hc : 0 < c := siteTailConstV2_pos hCE hcreg zero_lt_one
  have hC : 0 < C := siteEpsLowerConstV2_pos d zero_lt_one hCE.le
  refine ⟨min gammaE gammaR, c / 2, C, Creg, lt_min hgammaE hgammaR,
    half_pos hc, hC, hCreg, ?_⟩
  intro gamma P hP hgamma nu y eps hlow hu
  let M := cutoffABKModel P hP nu
  have hcM := cutoffABKModel_cstar P hP nu
  have hlog : 0 < |Real.log M.gamma| := abs_pos.mpr
    (Real.log_ne_zero_of_pos_of_ne_one M.shellPrefix.gamma_pos
      (ne_of_lt (lt_of_le_of_lt M.shellPrefix.gamma_le_quarter (by norm_num))))
  have hΛ : Real.rpow |Real.log M.gamma| (7 / 2) ≤
      Real.rpow (1 + |Real.log M.gamma|) (7 / 2) :=
    Real.rpow_le_rpow hlog.le (le_add_of_nonneg_left zero_le_one) (by norm_num)
  have hlo : C * Real.sqrt M.gamma * Real.rpow |Real.log M.gamma| (7 / 2) ≤ eps :=
    (mul_le_mul_of_nonneg_left hΛ (mul_nonneg hC.le (Real.sqrt_nonneg _))).trans hlow
  have hpos := pos_of_epsLowerV2 M zero_lt_one hCE.le hlo
  have htail := measureReal_compl_goodCubeEvent_le_v2 M hc hCE hcreg hCreg hpos hu
    (siteTailConstV2_le_error CE creg 1) (siteTailConstV2_le_range CE creg 1)
    (siteTailConstV2_le_regularity CE creg 1)
    (two_exp_mul_sqrt_mul_rpow_le_of_epsLowerV2 M zero_lt_one hlo)
    (hError M hcM (hgamma.trans (min_le_left _ _)))
    (hReg M hcM (hgamma.trans (min_le_right _ _)))
    (one_le_siteMarkovExponentV2_of_epsLower M hc zero_lt_one hCE.le hlo) 0 y
  have hgate := log_three_le_siteBadRateSqV2_of_epsLower M hc zero_lt_one hCE.le hlo
  change M.P.toMeasure.real (localexitLowShellEvent M Creg y eps)ᶜ ≤ _
  rw [measureReal_compl_localexitLowShellEvent]
  refine htail.trans ((localexit_absorbs_two hgate).trans ?_)
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have hz : (1 + |Real.log M.gamma|) ^ (-6 : ℤ) ≤ |Real.log M.gamma| ^ (-6 : ℤ) := by
    rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_neg, zpow_natCast,
      zpow_natCast]
    exact (inv_le_inv₀ (pow_pos (by positivity) _) (pow_pos hlog _)).mpr
      (pow_le_pow_left₀ hlog.le (le_add_of_nonneg_left zero_le_one) _)
  have he := mul_le_mul_of_nonneg_left hz
    (mul_nonneg (mul_nonneg (half_pos hc).le (sq_nonneg eps))
      (inv_nonneg.mpr M.shellPrefix.gamma_pos.le))
  refine he.trans_eq ?_
  unfold siteMarkovExponentV2
  ring

end SpontaneousStochasticity.Localexit
