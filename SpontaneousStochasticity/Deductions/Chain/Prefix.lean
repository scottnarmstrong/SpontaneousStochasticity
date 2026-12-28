module

public import SpontaneousStochasticity.Deductions.Interfaces
public import SpontaneousStochasticity.Deductions.Chain.Independence
import SpontaneousStochasticity.Chain.ShellContainment
import SpontaneousStochasticity.Localexit.ComparisonTail
import Algsuperdiff.Section5.Support.SmallGammaRpow

/-! # The uniform lower bound for a chain of comparison events -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Chain

open Homogenization MeasureTheory Set Gauss Localexit CoarseObservables
open Algsuperdiff.Section5.Support
open SpontaneousStochasticity.Chain
open scoped ENNReal

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem rate_le {c a ε : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    rate c a ε γ ≤ a^2 * ε^2 * γ⁻¹ ∧
      rate c a ε γ ≤ c * ε^2 * γ⁻¹ * gaussianLogScale γ ^ (-6 : ℤ) := by
  have hz : gaussianLogScale γ ^ (-6 : ℤ) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (gaussianLogScale_ge_one γ) (by norm_num)
  have h₁ : min c (a^2) * ε^2 * γ⁻¹ ≤ a^2 * ε^2 * γ⁻¹ := by
    gcongr
    exact min_le_right _ _
  have h₂ : min c (a^2) * ε^2 * γ⁻¹ ≤ c * ε^2 * γ⁻¹ := by
    gcongr
    exact min_le_left _ _
  exact ⟨(mul_le_of_le_one_right (by positivity) hz).trans h₁,
    mul_le_mul_of_nonneg_right h₂ (by positivity)⟩

/-- The probability of each shell failure satisfies the weighted recurrence budget. -/
theorem bad_bound (hP : ShellLaw d γ cstar P) (ν : Ioi (0 : ℝ))
    (reg a ε c : ℝ) (hc : 0 < c) (hγ : 0 < γ ∧ γ ≤ 1/32)
    (ht : 1 ≤ a * ε * (Real.sqrt γ)⁻¹)
    (hlow : ∀ y : Vec d, P.toMeasure (localexitLowShellEvent
      (cutoffABKModel P hP ν) reg y ε)ᶜ ≤ ENNReal.ofReal
        (Real.exp (-(c * ε^2 * γ⁻¹ * gaussianLogScale γ ^ (-6 : ℤ)))))
    (e : Vec d) (i n : ℕ) :
    P.toMeasure (bad hP ν reg a ε e i n) ≤ failureBound (rate c a ε γ) n := by
  have ⟨h₁, h₂⟩ := rate_le (γ := γ) (a := a) (ε := ε) hc hγ.1
  by_cases hn : n = 0
  · subst n
    change P.toMeasure (chainLevelZeroBad hP ν reg a ε e i) ≤ _
    have hb := chainLevelZeroBad_bound hP ν reg a ε e i hγ.1 ht
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlow (chainCenter e i))
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hl
    rw [← ofReal_measureReal (measure_ne_top P.toMeasure _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    exact hb.trans ((add_le_add (hl.trans (Real.exp_le_exp.mpr (neg_le_neg h₂)))
      (Real.exp_le_exp.mpr (neg_le_neg h₁))).trans_eq (by ring))
  · have hs : openCube (chainCenter e i) ((3 : ℝ) ^ (0 : ℤ)) ⊆
        openCube (chainCenter e i) ((3 : ℝ) ^ (n : ℤ)) := by
      rw [← chain_cubeSetAt_eq_openCube, ← chain_cubeSetAt_eq_openCube,
        cubeSetAt_eq_ball, cubeSetAt_eq_ball, zpow_zero, zpow_natCast]
      apply Metric.ball_subset_ball
      have h : (1 : ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
      linarith
    have hsub : bad hP ν reg a ε e i n ⊆
        {w | a * ε * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (-(n : ℝ) / 8) <
          chainShellSize (n : ℤ) (chainCenter e i) (w (n : ℤ))} := by
      intro w hw
      simp only [bad, ite_eq_right hn, mem_ofPred_eq] at hw
      exact hw.trans_le (chainShellSize_le_of_cube_subset hs _)
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal (measure_ne_top P.toMeasure _)]
    apply ENNReal.ofReal_le_ofReal
    refine (chainShellSize_large_tail hP ν (Nat.pos_of_ne_zero hn) _ a ε hγ ht).trans ?_
    unfold chainLargeShellFailure
    have hpow : (3 : ℝ) ^ (3 / 2 * (n : ℝ)) ≤ (3 : ℝ) ^ ((7/4-2*γ) * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by linarith only [hγ.2]) (Nat.cast_nonneg _))
    have hmul := mul_le_mul h₁ hpow (by positivity) (mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg ε)) (inv_nonneg.mpr hγ.1.le))
    exact (Real.exp_le_exp.mpr (neg_le_neg hmul)).trans (by
      have hexp := Real.exp_pos (-(rate c a ε γ * (3 : ℝ) ^ (3 / 2 * (n : ℝ))))
      linarith only [hexp])

/-- Lemma 9.6 with the low-shell estimate and injection allowance explicit. -/
theorem «prefix» : prefixStmt := by
  intro d hd cstar hcstar reg inj ε c hreg hinj hε hc
  obtain ⟨a, ha, hbudget⟩ := allowance hinj
  obtain ⟨g, hg⟩ := rate_cutoff d hc ha hε.1
  refine ⟨g, fun γ hγ P hP ν hlow e he N => ?_⟩
  have ⟨ht, hr⟩ := hg γ hγ
  refine (clear_probability P.toMeasure (bad hP ν reg a ε e) (reach d)
    (failureBound (rate c a ε γ))
    (fun i n => bad_bound hP ν reg a ε c hc ⟨hγ.1, hγ.2.trans g.2.2⟩ ht hlow e i n)
    (remote_independence hP ν reg a ε e he) (weighted_sum d hr) N).trans ?_
  exact measure_mono (clear_comparison hP ν reg a inj ε e N
    (hbudget _ (mul_nonneg hε.1.le (inv_nonneg.mpr (Real.sqrt_nonneg _)))))

/-- Lemma 9.6 in the form with the low-shell regularity supplied by the comparison estimate. -/
theorem chainComparison (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Creg : ℝ, 0 < Creg ∧ ∀ a₀ : ℝ, 0 < a₀ →
      ∀ eps ∈ Ioc (0 : ℝ) (1 / 4),
        ∃ g : ℝ, 0 < g ∧ g ≤ 1 / 32 ∧
          ∀ {gamma : ℝ}, 0 < gamma → gamma ≤ g →
            ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
              (nu : Ioi (0 : ℝ)) (e : Vec d), euclideanNorm e = 1 →
                ∀ N : ℕ, ENNReal.ofReal (Real.exp (-(N : ℝ))) ≤
                  P.toMeasure (⋂ j ∈ Finset.range N,
                    localexitComparisonEvent hP nu Creg a₀ (chainCenter e j) eps) := by
  obtain ⟨g₀, c, C, reg, hg₀, hc, hC, hreg, htail⟩ := localexitLowShellEvent_tail d cstar hcstar
  refine ⟨reg, hreg, fun inj hinj ε hε => ?_⟩
  obtain ⟨g₁, hp⟩ := «prefix» d hd cstar hcstar reg inj ε c hreg hinj hε hc
  obtain ⟨g₂, hg₂, hfloor⟩ := exists_sqrt_mul_abs_log_rpow_le
    (K := C * (2 : ℝ) ^ (7 / 2 : ℝ)) (q := 7 / 2) (eps := ε)
    (by positivity) (by norm_num) hε.1
  refine ⟨min g₁.1 (min g₀ g₂), lt_min g₁.2.1 (lt_min hg₀ hg₂),
    (min_le_left _ _).trans g₁.2.2, ?_⟩
  intro γ hγ hg P hP ν e he N
  have hγ₁ := hg.trans (min_le_left _ _)
  have hγ₀ := hg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₂ := hg.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlog := one_le_abs_log hγ (hγ₁.trans (g₁.2.2.trans (by norm_num : (1/32 : ℝ) ≤ 1/4)))
  have hΛ : 1 + |Real.log γ| ≤ 2 * |Real.log γ| := by linarith
  have hsmall : C * Real.sqrt γ * (1 + |Real.log γ|) ^ (7 / 2 : ℝ) ≤ ε := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hΛ (by norm_num))
      (by positivity : 0 ≤ C * Real.sqrt γ)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _)]
    calc
      _ = C * (2 : ℝ) ^ (7 / 2 : ℝ) * (Real.sqrt γ * |Real.log γ| ^ (7 / 2 : ℝ)) := by ring
      _ ≤ ε := hfloor γ hγ hγ₂
  have h := hp γ ⟨hγ, hγ₁⟩ P hP ν (fun y => by
    rw [← ofReal_measureReal (measure_ne_top P.toMeasure _)]
    exact ENNReal.ofReal_le_ofReal (htail hP hγ₀ ν y ε hsmall hε.2)) e he N
  simpa only [Finset.mem_range] using h

end
end SpontaneousStochasticity.Deductions.Chain
