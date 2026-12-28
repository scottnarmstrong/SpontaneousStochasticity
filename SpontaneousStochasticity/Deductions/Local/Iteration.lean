module

public import SpontaneousStochasticity.Interfaces.Iterate
import SpontaneousStochasticity.Iterate.BlockCount
import SpontaneousStochasticity.ABKHomogenization.ActiveScale
import SpontaneousStochasticity.Iterate.Ratio
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
import SpontaneousStochasticity.Iterate.SensitivityBase
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The uniform rate for viscosity sensitivity and the local pairing -/

public section

namespace SpontaneousStochasticity.Deductions.Local

open Iterate BlockExpansion

open Interfaces.Contract MeasureTheory ABKHomogenization
open scoped ENNReal

/-- Scaling and size bounds of Lemma 3.8. -/
@[expose] def Scaling : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar),
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma), gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          ∀ (m : ℤ) (nu : {v : ℝ // 0 < v}),
            let D : {v : ℝ // 0 < v} := ⟨Real.sqrt (cstar / gamma),
              Real.sqrt_pos.2 (div_pos hcstar hgamma)⟩
            let sigma := (effectiveDiffusivity P hP m nu : ℝ)
            let profile := Real.sqrt (nu.1 ^ 2 + cstar * gamma⁻¹ *
              (3 : ℝ) ^ (2 * gamma * (m : ℝ)))
            let nu' : {v : ℝ // 0 < v} := ⟨(3 : ℝ) ^ (-gamma * (m : ℝ)) * nu.1,
              mul_pos (Real.rpow_pos_of_pos (by norm_num) _) nu.2⟩
            (sigma = (3 : ℝ) ^ (gamma * (m : ℝ)) * (effectiveDiffusivity P hP 0 nu' : ℝ)) ∧
            (1 / 2 ≤ sigma / profile ∧ sigma / profile ≤ 2) ∧
              (∀ j : ℤ, j ≤ m →
                1 / 2 ≤ sigma / (effectiveDiffusivity P hP j nu : ℝ) ∧
                  sigma / (effectiveDiffusivity P hP j nu : ℝ) ≤
                    2 * (3 : ℝ) ^ (gamma * ((m - j : ℤ) : ℝ))) ∧
              (1 / 2) * D.1 * (3 : ℝ) ^ (gamma * (m : ℝ)) ≤ sigma ∧
              (activeScale D ⟨gamma, hgamma⟩ nu ≤ m →
                sigma ≤ 2 * D.1 * (3 : ℝ) ^ (gamma * (m : ℝ)))

/-- Squaring the inviscid diffusivity profile gives the variance term of Lemma 3.8. -/
theorem rate_profile_sq (gamma cstar : ℝ) (hg : 0 < gamma) (hc : 0 < cstar)
    (m : ℤ) :
    (Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (m : ℝ))) ^ 2 =
      cstar * gamma⁻¹ * (3 : ℝ) ^ (2 * gamma * (m : ℝ)) := by
  rw [mul_pow, Real.sq_sqrt (div_nonneg hc.le hg.le), div_eq_mul_inv,
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3) _ 2]
  congr 2
  push_cast
  ring

private theorem rate_profile_bounds {nu A T : ℝ} (hnu : 0 < nu) (hA : 0 ≤ A)
    (hT : 1 ≤ T) (hlo : nu * T ≤ max nu A) (hhi : A ≤ 12 * nu * T) :
    nu * T ≤ Real.sqrt (nu ^ 2 + A ^ 2) ∧
      Real.sqrt (nu ^ 2 + A ^ 2) ≤ 13 * nu * T := by
  have hn := Real.le_sqrt_of_sq_le (show nu ^ 2 ≤ nu ^ 2 + A ^ 2 from
    le_add_of_nonneg_right (sq_nonneg A))
  have ha := Real.le_sqrt_of_sq_le (show A ^ 2 ≤ nu ^ 2 + A ^ 2 from
    le_add_of_nonneg_left (sq_nonneg nu))
  refine ⟨hlo.trans (max_le hn ha), ?_⟩
  have hsum : Real.sqrt (nu ^ 2 + A ^ 2) ≤ nu + A := by
    apply (Real.sqrt_le_iff).2
    exact ⟨add_nonneg hnu.le hA, by nlinarith only [mul_nonneg hnu.le hA]⟩
  have hnT : nu ≤ nu * T := le_mul_of_one_le_right hnu.le hT
  linarith only [hsum, hnT, hhi]

/-- The two-sided estimate at and around the activation scale, uniformly in
the shell law and viscosity. -/
private theorem rate_effectiveDiffusivity_ratio (size : Scaling) (d : ℕ) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ) (hg : 0 < gamma), gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : Set.Ioi (0 : ℝ)) (m : ℤ),
          let D : Set.Ioi (0 : ℝ) := ⟨Real.sqrt (cstar / gamma), Real.sqrt_pos.2 (div_pos hc hg)⟩
          let a := activeScale D ⟨gamma, hg⟩ nu
          let T := (3 : ℝ) ^ (gamma * (max (m - a) 0 : ℤ))
          (1 / 2) * T ≤ (effectiveDiffusivity P hP m nu : ℝ) / nu.1 ∧
            (effectiveDiffusivity P hP m nu : ℝ) / nu.1 ≤ C * T := by
  obtain ⟨g0, hg0, hg032, hrel⟩ := size d cstar hc
  refine ⟨g0, 26, hg0, hg032, by norm_num, ?_⟩
  intro gamma hg hgam P hP nu m D a T
  have hnu : 0 < (nu : ℝ) := nu.2
  let A (j : ℤ) := D.1 * (3 : ℝ) ^ (gamma * (j : ℝ))
  have hA (j : ℤ) : 0 ≤ A j := mul_nonneg D.2.le (Real.rpow_nonneg (by norm_num) _)
  have hAt := (activeScale_characterization D ⟨gamma, hg⟩ nu a).mp rfl
  change A (a - 1) < 4 * nu.1 ∧ 4 * nu.1 ≤ A a at hAt
  have h3 : (3 : ℝ) ^ gamma ≤ 3 := by
    calc
      _ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (hgam.trans (hg032.trans (by norm_num)))
      _ = _ := Real.rpow_one _
  have ha12 : A a ≤ 12 * nu.1 := by
    have hstep : A a = (3 : ℝ) ^ gamma * A (a - 1) := by
      have he := rate_inviscid_profile D.1 gamma (a - 1) a
      rwa [show a - (a - 1) = 1 by omega, Int.cast_one, mul_one] at he
    rw [hstep]
    calc
      _ ≤ 3 * A (a - 1) := mul_le_mul_of_nonneg_right h3 (hA _)
      _ ≤ _ := by linarith only [hAt.1]
  have hT : 1 ≤ T := Real.one_le_rpow (by norm_num)
    (mul_nonneg hg.le (by exact_mod_cast (le_max_right (m - a) (0 : ℤ))))
  have ⟨hmin, hmax⟩ : nu.1 * T ≤ max nu.1 (A m) ∧ A m ≤ 12 * nu.1 * T := by
    by_cases hm : a ≤ m
    · have hTm : T = (3 : ℝ) ^ (gamma * ((m - a : ℤ) : ℝ)) := by
        dsimp only [T]
        rw [max_eq_left (sub_nonneg.mpr hm)]
      have he : A m = T * A a := by rw [hTm]; exact rate_inviscid_profile D.1 gamma a m
      have hT0 := zero_le_one.trans hT
      constructor
      · apply le_max_of_le_right
        rw [he, mul_comm nu.1]
        exact mul_le_mul_of_nonneg_left (by linarith only [hAt.2, hnu]) hT0
      · rw [he, mul_comm T]
        exact mul_le_mul_of_nonneg_right ha12 hT0
    · have hTm : T = 1 := by
        dsimp only [T]
        rw [max_eq_right (by omega), Int.cast_zero, mul_zero, Real.rpow_zero]
      rw [hTm, mul_one, mul_one]
      have hAm : A m < 4 * nu.1 := by
        by_contra! h
        exact hm ((activeScale_le_iff D ⟨gamma, hg⟩ nu m).2 h)
      exact ⟨le_max_left _ _, by linarith only [hAm, hnu]⟩
  obtain ⟨hlo, hhi⟩ := rate_profile_bounds nu.2 (hA m) hT hmin hmax
  have hu := (hrel gamma hg hgam P hP m nu).2.1
  rw [← rate_profile_sq gamma cstar hg hc m] at hu
  have hp : 0 < Real.sqrt (nu.1 ^ 2 + A m ^ 2) := lt_of_lt_of_le (mul_pos nu.2 (zero_lt_one.trans_le hT)) hlo
  have hl := (le_div_iff₀ hp).mp hu.1
  have hh := (div_le_iff₀ hp).mp hu.2
  change 1 / 2 * T ≤ _ ∧ _ ≤ 26 * T
  rw [le_div_iff₀ nu.2, div_le_iff₀ nu.2]
  constructor <;> linarith only [hl, hh, hlo, hhi]

private theorem rate_ratio_power {ν s C T k : ℝ} (hν : 0 < ν) (hs : 0 < s) (hC : 0 < C)
    (hT : 0 < T) (hk : 0 ≤ k) (hr : s / ν ≤ C * T) :
    T ^ (-k) ≤ C ^ k * (ν / s) ^ k := by
  have hh : T⁻¹ ≤ C * (ν / s) := by
    rw [← mul_div_assoc, le_div_iff₀ hs, inv_mul_eq_div, div_le_iff₀ hT]
    have h := (div_le_iff₀ hν).mp hr
    convert h using 1
    ring
  rw [Real.rpow_neg hT.le, ← Real.inv_rpow hT.le,
    ← Real.mul_rpow hC.le (div_nonneg hν.le hs.le)]
  exact Real.rpow_le_rpow (inv_nonneg.mpr hT.le) hh hk

private theorem rate_blockWidth_pos {cb γ : ℝ} (hcb : 0 < cb) (hγ : 0 < γ) {h : ℤ}
    (hh : cb * (Real.sqrt γ)⁻¹ ≤ (h : ℝ)) : 0 < h := by
  have hh' : 0 < (h : ℝ) := (mul_pos hcb (inv_pos.mpr (Real.sqrt_pos.2 hγ))).trans_le hh
  exact_mod_cast hh'

/-- The complete-block iteration with the activation-scale comparison. Proposition 2.5, first
estimate starts with the fourth moment of Lemma 4.16. -/
theorem rateIterate (hp : pairingStmt) (size : Scaling)
    (h_contract : contractionStmt) : Interfaces.Iterate.rateIterateStmt := by
  intro d cstar hcstar hd
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  intro Creg hreg
  obtain ⟨cb, γc, hcb, hcb₁, hγc, hγc', htup⟩ := h_contract d cstar hcstar hd Creg hreg
  obtain ⟨C₀, γb, hC₀, hγb, _, _, hpair⟩ := hp d cstar hcstar hd Creg hreg
  obtain ⟨_, _, γreg, _, _, _, hγreg, _, _, _⟩ := hreg
  obtain ⟨γr, Cr, hγr, _, hCr, hratio⟩ := rate_effectiveDiffusivity_ratio size d cstar hcstar
  let γ₀ := min (min γc γr) (min γb (min γreg (C₀⁻¹ ^ 2)))
  have hγ₀ : 0 < γ₀ := by dsimp only [γ₀]; positivity
  have hγ₀c : γ₀ ≤ γc := (min_le_left _ _).trans (min_le_left _ _)
  have hγ₀r : γ₀ ≤ γr := (min_le_left _ _).trans (min_le_right _ _)
  have hγ₀b : γ₀ ≤ γb := (min_le_right _ _).trans (min_le_left _ _)
  have hγ₀reg : γ₀ ≤ γreg := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₀C : γ₀ ≤ C₀⁻¹ ^ 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let κ := cb / Real.log 3
  have hlog : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three
  have hκ : 0 < κ := div_pos hcb (zero_lt_one.trans hlog)
  have hκ₁ : κ < 1 := (div_lt_one (zero_lt_one.trans hlog)).2 (hcb₁.trans_lt hlog)
  refine ⟨cb, 2 * Real.exp cb * Cr ^ κ, γ₀, hcb, hcb₁, by positivity, hγ₀,
    hγ₀c.trans hγc', hκ, hκ₁, ?_⟩
  intro γ hγ hγle
  obtain ⟨h, w, htuple⟩ := htup γ hγ (hγle.trans hγ₀c)
  refine ⟨h, w, htuple, ?_⟩
  intro P hP ν m a N V b q
  obtain ⟨hh₀, hh₁, _, hw₁, hstep⟩ := htuple
  have hh := rate_blockWidth_pos hcb hγ hh₀
  let g := Real.sqrt γ
  have hg : 0 < g := Real.sqrt_pos.2 hγ
  have hγ32 := hγle.trans (hγ₀c.trans hγc')
  have hg₁ : g ≤ 1 := (Real.sqrt_le_iff).2 ⟨zero_le_one, by linarith only [hγ32]⟩
  have hgC : g * C₀ ≤ 1 := by
    have hg' := Real.sqrt_le_sqrt (hγle.trans hγ₀C)
    rw [Real.sqrt_sq (inv_nonneg.mpr hC₀.le)] at hg'
    exact (le_div_iff₀ hC₀).mp (by simpa only [one_div] using hg')
  let m₀ := m - h * N
  let E (j : ℤ) := ENNReal.ofReal (cutoffSensitivity P hP j ν) +
    ENNReal.ofReal w * Pairing.localPairingFourthMoment hP Creg j ν
  let δ : ℝ := 1 - cb * g
  have hδ : 0 ≤ δ := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right hcb₁ hg.le).trans (by simpa only [one_mul] using hg₁))
  have hstart : E m₀ ≤ ENNReal.ofReal 2 := by
    have h₁ := ENNReal.ofReal_le_ofReal (cutoffSensitivity_le_one hP m₀ ν)
    have h₂ := hpair γ hγ (hγle.trans hγ₀b) P hP m₀ ν 0 |>.2.2.2.1
    calc
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal g * ENNReal.ofReal C₀ :=
        add_le_add h₁ (mul_le_mul' (ENNReal.ofReal_le_ofReal hw₁) h₂)
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hg.le hC₀.le)]
        exact ENNReal.ofReal_le_ofReal (by linarith only [hgC])
  have hcount : 0 ≤ N ∧ (0 < N → a ≤ m₀) := rate_completeBlocks (a := a) (m := m) hh
  obtain ⟨hN, hactive⟩ := hcount
  refine ⟨?_, rate_block_decay hγ hγ32 hcb hcb₁ hh hh₁ a m, ?_⟩
  · by_cases hz : N = 0
    · have hzero : m₀ = m := by dsimp only [m₀]; rw [hz, mul_zero, sub_zero]
      change E m ≤ ENNReal.ofReal (2 * δ ^ N)
      rw [hz, zpow_zero, mul_one, ← hzero]
      exact hstart
    have ha := hactive (lt_of_le_of_ne hN (Ne.symm hz))
    have hblocks (n : ℕ) : E (m₀ + h * n) ≤ ENNReal.ofReal (2 * δ ^ n) := by
      induction n with
      | zero => simpa only [Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one] using hstart
      | succ n ih =>
        have haj : a ≤ m₀ + h * (n : ℤ) :=
          ha.trans (le_add_of_nonneg_right (mul_nonneg hh.le (Int.natCast_nonneg n)))
        have hrec : E (m₀ + h * n + h) ≤ ENNReal.ofReal δ * E (m₀ + h * n) := hstep P hP ν _ haj
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine hrec.trans ((mul_le_mul' le_rfl ih).trans_eq ?_)
        rw [← ENNReal.ofReal_mul hδ, pow_succ]
        congr 1
        ring
    have hlast : m₀ + h * (N.toNat : ℤ) = m := by
      rw [Int.toNat_of_nonneg hN]
      exact sub_add_cancel m (h * N)
    change E m ≤ ENNReal.ofReal (2 * δ ^ N)
    calc
      _ ≤ ENNReal.ofReal (2 * δ ^ N.toNat) := by simpa only [hlast] using hblocks N.toNat
      _ = _ := by rw [← zpow_natCast, Int.toNat_of_nonneg hN]
  · let L : ℝ := (max (m - a) 0 : ℤ)
    let T := (3 : ℝ) ^ (γ * L)
    let s := (effectiveDiffusivity P hP m ν : ℝ)
    have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
    have hT : 0 < T := Real.rpow_pos_of_pos (by norm_num) _
    have hr : s / ν.1 ≤ Cr * T := (hratio γ hγ (hγle.trans hγ₀r) P hP ν m).2
    have hpow := rate_ratio_power ν.2 hs hCr hT hκ.le hr
    have he : T ^ (-κ) = (3 : ℝ) ^ (-κ * γ * L) := by
      dsimp only [T]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring
    change 2 * Real.exp cb * (3 : ℝ) ^ (-κ * γ * L) ≤
      2 * Real.exp cb * Cr ^ κ * (ν.1 / s) ^ κ
    rw [← he, mul_assoc (2 * Real.exp cb) (Cr ^ κ)]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)

end SpontaneousStochasticity.Deductions.Local
