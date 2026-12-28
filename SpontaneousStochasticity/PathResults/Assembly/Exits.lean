module

public import SpontaneousStochasticity.PathResults.Interfaces.Scales
import SpontaneousStochasticity.Goodexit.ExitAtScale
import SpontaneousStochasticity.Goodexit.FiniteCube
import SpontaneousStochasticity.Goodexit.OneCube
import SpontaneousStochasticity.Goodexit.ExitProbability
import SpontaneousStochasticity.Goodexit.GoodCubeTorsion

/-! # The common exit depth and its Laplace and probability bounds -/

public section

namespace SpontaneousStochasticity.PathResults

open Goodexit
open Homogenization MarkovProcess MeasureTheory Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Algsuperdiff.Process.ContinuousPath
open scoped ENNReal NNReal

private theorem exit_contraction_pow_le (q : ℝ≥0∞) (hq0 : 0 < q) (hq1 : q < 1)
    (a b : ℝ) :
    q ^ ⌈b / a⌉₊ ≤ ENNReal.ofReal (Real.exp (- (-Real.log q.toReal / a) * b)) := by
  have hqf : q ≠ ⊤ := (hq1.trans ENNReal.one_lt_top).ne
  have hq' := ENNReal.toReal_pos hq0.ne' hqf
  have hq1' : q.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal hqf ENNReal.one_ne_top).2 hq1
  conv_lhs => rw [← ENNReal.ofReal_toReal hqf, ← ENNReal.ofReal_pow hq'.le,
    ← Real.exp_log hq', ← Real.exp_nat_mul]
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h := mul_le_mul_of_nonpos_right (Nat.le_ceil (b / a)) (Real.log_nonpos hq'.le hq1'.le)
  calc
    (⌈b / a⌉₊ : ℝ) * Real.log q.toReal ≤ b / a * Real.log q.toReal := h
    _ = - (-Real.log q.toReal / a) * b := by ring

/-- Proposition 3.10. The contraction at one good cube iterates along the
chain at every eligible scale. Optimizing the scale gives the time estimate. -/
theorem cubeExits : cubeExitsStmt := by
  intro d hd cstar hcstar
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Creg, hCreg, htail⟩ := translatedExitDepth_tail d cstar hcstar
  obtain ⟨gT, Cinj, Ctors, ep, hgT, _, hCinj, hCtors, hep, htors⟩ :=
    exit_torsion_bounds_on_good_cube d hd cstar hcstar Creg hCreg
  obtain ⟨gP, cP, Cfloor, hgP, hcP, hCfloor, htail⟩ := htail Cinj hCinj
  obtain ⟨gE, hgE, hacc⟩ := exit_percolation_accuracy_window hCfloor.le hep
  obtain ⟨gS, hgS, hgS32, hscale⟩ := exit_scale_parameters cstar hcstar
  obtain ⟨q', hq', hone⟩ :=
    exit_one_cube_laplace Ctors.toNNReal (Ctors⁻¹).toNNReal (Real.toNNReal_pos.2 (inv_pos.2 hCtors))
  let q := max q' (1 / 2)
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq1 : q < 1 := max_lt hq' (by norm_num)
  have hqf : q ≠ ⊤ := (hq1.trans ENNReal.one_lt_top).ne
  have hqR := ENNReal.toReal_pos hq0.ne' hqf
  have hqR1 : q.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal hqf ENNReal.one_ne_top).2 hq1
  let ce := -Real.log q.toReal / (4 * (5 : ℝ) ^ d)
  have hce : 0 < ce := div_pos (neg_pos.mpr (Real.log_neg hqR hqR1)) (by positivity)
  obtain ⟨delta, hdelta, hdelta4, hscale⟩ := hscale ce hce
  let rate := min (cP * ep ^ (2 : ℕ)) (ce * delta ^ (2 : ℕ) / 2)
  have hrate : 0 < rate := lt_min (by have := hep.1; positivity) (by positivity)
  let g := min (min gT gP) (min gE gS)
  have hg : g ∈ Ioc (0 : ℝ) (1 / 32) :=
    ⟨lt_min (lt_min hgT hgP) (lt_min hgE hgS),
      (min_le_right _ _).trans ((min_le_right _ _).trans hgS32)⟩
  refine ⟨⟨g, hg⟩, ⟨Creg, siteThresholdConst Cinj, ep, ⟨delta, hdelta, hdelta4⟩⟩, ce, rate⁻¹,
    hce, inv_pos.2 hrate, ?_⟩
  intro gamma hgamma P hP ν m
  obtain ⟨nu, hnu⟩ := ν
  change 0 < nu at hnu
  obtain ⟨hPrefix, j1, j2, j3, j4, hcs⟩ := hP
  let M : ABKModel d := ⟨nu, hnu, gamma, P, hPrefix, j1, j2, j3, j4⟩
  have hMcs : Disorder.cstar M = cstar := hcs
  let gamma32 : 0 < gamma ∧ gamma ≤ 1 / 32 := ⟨hgamma.1, hgamma.2.trans hg.2⟩
  have hg' := hgamma.2
  have hgT' := hg'.trans ((min_le_left (min gT gP) _).trans (min_le_left _ _))
  have hgP' := hg'.trans ((min_le_left (min gT gP) _).trans (min_le_right _ _))
  have hgE' := hg'.trans ((min_le_right (min gT gP) _).trans (min_le_left _ _))
  have hgS' := hg'.trans ((min_le_right (min gT gP) _).trans (min_le_right _ _))
  let Y := translatedExitDepth M Creg (siteThresholdConst Cinj) ep m
  refine ⟨translatedExitDepth_measurable M Creg (siteThresholdConst Cinj) ep m, ?_, ?_, ?_, ?_⟩
  · intro z j
    let jz := ShellField.translateSequence z j
    change 1 ≤ centeredExitDepth M Creg (siteThresholdConst Cinj) ep m jz
    by_cases hjz : jz ∈ OmegaReg d gamma
    · rw [centeredExitDepth_on_regular M Creg (siteThresholdConst Cinj) ep m ⟨jz, hjz⟩]
      refine le_trans ?_ (le_max_left _ _)
      classical
      unfold cutoffExitDepth exitFailureDepth
      exact le_iSup_of_le 0 (by simp)
    · rw [centeredExitDepth_of_not_regular M Creg (siteThresholdConst Cinj) ep m hjz]
      exact le_top
  · intro z j
    have hz : ShellField.translateSequence 0 (ShellField.translateSequence z j) =
        ShellField.translateSequence z j := funext fun n => ShellField.translate_zero _
    change Y z j = Y 0 (ShellField.translateSequence z j)
    unfold Y translatedExitDepth
    rw [hz]
  · intro z N hN
    refine (htail M hMcs hgP' ep (hacc gamma hgamma.1 hgE') m z N hN).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    have hgammaInv : 0 ≤ gamma⁻¹ := inv_nonneg.2 hgamma.1.le
    have hlog : 0 ≤ |Real.log gamma| ^ (-6 : ℤ) := zpow_nonneg (abs_nonneg _) _
    have hpow : 0 ≤ (3 : ℝ) ^ N := by positivity
    rw [inv_inv]
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hgammaInv) hlog) hpow)
  · intro z j y hy negative L K hL τ
    change Y z j.1 = (y : ℕ∞) at hy
    have lap (n : ℤ) (hn : n ≤ m - 3) (hny : n ≤ m - (y : ℤ))
        (x : Vec d) (hx : x ∈ openCube z ((3 : ℝ) ^ (m-1))) :
        (∫⁻ w, discountedStoppingWeight (lengthTimeScale nu cstar gamma ((3 : ℝ) ^ n))⁻¹
          τ w ∂(L x).toMeasure) ≤ ENNReal.ofReal (Real.exp (-(ce * (3 : ℝ) ^ (m-n)))) := by
      let k := (m - n).toNat
      have hk : (k : ℤ) = m - n := by dsimp only [k]; omega
      have hnk : m - (k : ℤ) = n := by omega
      have h16 : 16 ≤ (3 : ℝ) ^ k :=
        le_trans (by norm_num : (16 : ℝ) ≤ 3 ^ 3) (pow_le_pow_right₀ (by norm_num) (by omega))
      have hYk : Y z j.1 ≤ (k : ℕ∞) := by
        rw [hy, ENat.natCast_le_natCast]
        omega
      have hLaplace := exit_admissible_laplace_at_scale M hcstar hCinj hep.1.le hCtors
        gamma32 z m k h16 j negative hYk L K hL q hqf
        (fun U hU T hT hup x hx => (hone L K hL.1 U hU T hT hup x hx).trans (le_max_left _ _))
        (fun a => htors M hMcs gamma32 hgT' (Gauge.translateOmegaReg z j) negative (m - (k : ℤ)) a)
        x hx
      dsimp only at hLaplace
      rw [hnk] at hLaplace
      rw [← hk, zpow_natCast]
      rw [show -(ce * (3 : ℝ) ^ k) = -ce * (3 : ℝ) ^ k by ring]
      exact hLaplace.trans (exit_contraction_pow_le q hq0 hq1 _ ((3 : ℝ) ^ k))
    refine ⟨fun n hn hn' => lap n hn hn', ?_⟩
    intro t ht b hthreshold x hx
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    have hb : 0 ≤ b := by
      change 0 ≤ displacementMinScale nu cstar gamma (t : ℝ) m
      unfold displacementMinScale
      have hγ := hgamma.1
      positivity
    change Threshold.exitThreshold delta gamma (Y z j.1) ≤ ENNReal.ofReal b at hthreshold
    rw [hy, Threshold.exitThreshold_natCast, Threshold.exitThresholdCoefficient,
      mul_assoc, ENNReal.ofReal_le_ofReal_iff hb] at hthreshold
    obtain ⟨n, hn, h16, hsmall, htime⟩ :=
      hscale gamma hgamma.1 hgS' nu t hnu ht' m y hthreshold
    let k := (m - n).toNat
    have hk : (k : ℤ) = m - n := by dsimp only [k]; omega
    have hratio : (3 : ℝ) ^ m / (3 : ℝ) ^ n = (3 : ℝ) ^ k := by
      rw [← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), ← hk, zpow_natCast]
    rw [hratio] at h16 hsmall htime
    let T := lengthTimeScale nu cstar gamma ((3 : ℝ) ^ n)
    have hT : 0 < T := by
      dsimp only [T]
      rw [exit_diffusive_time_eq]
      have hγ := hgamma.1
      positivity
    have hk3 : 3 ≤ k := by
      by_contra! h
      have h' := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : k ≤ 2)
      norm_num at h'
      linarith
    have hLaplace' := lap n (by omega) (by omega) x hx
    rw [← hk, zpow_natCast] at hLaplace'
    have hU := (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ m)).isOpen
    refine (exit_probability_le_of_laplace (L x).toMeasure _ hU t hT hce htime hsmall hLaplace').trans ?_
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hr : rate ≤ ce * delta ^ (2 : ℕ) / 2 := min_le_right _ _
    calc
      -(ce * delta ^ (2 : ℕ) / 2) * b ≤ -(rate * b) := by
        rw [neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_right hr hb)
      _ = -b / rate⁻¹ := by rw [div_inv_eq_mul]; ring

end SpontaneousStochasticity.PathResults
