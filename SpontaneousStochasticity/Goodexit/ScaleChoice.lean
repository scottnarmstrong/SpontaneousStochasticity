module

public import SpontaneousStochasticity.Goodexit.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The auxiliary scale in the cube-exit estimate

The upper and lower halves of the triadic straddle give the diffusive time
cost and the number of cells, respectively.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Algsuperdiff.Section5.Support

private theorem scale_inviscid_time_ratio {D gamma delta t R r : ℝ}
    (hD : 0 < D) (hgamma : 0 < gamma) (hg1 : gamma < 1)
    (hδ : 0 < delta) (ht : 0 < t) (hR : 0 < R) (hr : 0 < r)
    (h : D * (t / (delta * R)) ^ (1 - gamma)⁻¹ < 3 * r) :
    t * (D * r ^ gamma) / (R * r) ≤ 3 * D ^ gamma * delta := by
  have hg : 0 < 1 - gamma := sub_pos.mpr hg1
  let u := t / (delta * R)
  have hu : 0 < u := div_pos ht (mul_pos hδ hR)
  have hp := Real.rpow_le_rpow (mul_nonneg hD.le (Real.rpow_nonneg hu.le _)) h.le hg.le
  change (D * u ^ (1 - gamma)⁻¹) ^ (1 - gamma) ≤ (3 * r) ^ (1 - gamma) at hp
  rw [Real.mul_rpow hD.le (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le,
    inv_mul_cancel₀ hg.ne', Real.rpow_one, Real.mul_rpow (by norm_num) hr.le] at hp
  have h3 : (3 : ℝ) ^ (1 - gamma) ≤ 3 :=
    Real.rpow_le_self_of_one_le (by norm_num) (sub_le_self _ hgamma.le)
  have hdp : D ^ (1 - gamma) * D ^ gamma = D := by
    rw [← Real.rpow_add hD, sub_add_cancel, Real.rpow_one]
  have hrp : r ^ (1 - gamma) * r ^ gamma = r := by
    rw [← Real.rpow_add hr, sub_add_cancel, Real.rpow_one]
  have h := mul_le_mul_of_nonneg_right
    (hp.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hr.le _)))
    (mul_nonneg (Real.rpow_nonneg hD.le gamma) (Real.rpow_nonneg hr.le gamma))
  have hs : D * u * r ^ gamma ≤ 3 * D ^ gamma * r := by
    calc
      D * u * r ^ gamma =
          (D ^ (1 - gamma) * u) * (D ^ gamma * r ^ gamma) := by
        nth_rw 1 [← hdp]
        ring
      _ ≤ (3 * r ^ (1 - gamma)) * (D ^ gamma * r ^ gamma) := h
      _ = 3 * D ^ gamma * (r ^ (1 - gamma) * r ^ gamma) := by ring
      _ = 3 * D ^ gamma * r := by rw [hrp]
  rw [div_le_iff₀ (mul_pos hR hr)]
  have he : t * (D * r ^ gamma) = (D * u * r ^ gamma) * (delta * R) := by
    dsimp only [u]
    field_simp
  rw [he]
  exact (mul_le_mul_of_nonneg_right hs (mul_nonneg hδ.le hR.le)).trans_eq (by ring)

/-- The upper side of the straddle gives precisely the time cost of Step 4. -/
theorem exit_scale_laplace_cost {nu cstar gamma delta t : ℝ} {m n : ℤ}
    (hν : 0 < nu) (hc : 0 < cstar) (hγ : 0 < gamma) (hg1 : gamma < 1)
    (hδ : 0 < delta) (ht : 0 < t)
    (hD : (Real.sqrt (cstar / gamma)) ^ gamma ≤ 2)
    (hupper : auxiliaryScaleBound nu cstar gamma delta t m < 3 * (3 : ℝ) ^ n) :
    t / lengthTimeScale nu cstar gamma ((3 : ℝ) ^ n) ≤
      3 * Real.sqrt 5 * delta * ((3 : ℝ) ^ m / (3 : ℝ) ^ n) := by
  let R := (3 : ℝ) ^ m
  let r := (3 : ℝ) ^ n
  let D := Real.sqrt (cstar / gamma)
  have hr : 0 < r := zpow_pos (by norm_num) n
  have hR : 0 < R := zpow_pos (by norm_num) m
  have hDpos : 0 < D := Real.sqrt_pos.2 (div_pos hc hγ)
  have hDsq : D ^ (2 : ℕ) = cstar * gamma⁻¹ := by
    dsimp only [D]
    rw [Real.sq_sqrt (div_nonneg hc.le hγ.le), div_eq_mul_inv]
  have hsq : (D * r ^ gamma) ^ (2 : ℕ) = cstar * gamma⁻¹ * r ^ (2 * gamma) := by
    rw [mul_pow, hDsq, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    simp only [Nat.cast_ofNat, mul_comm gamma]
  rw [auxiliaryScaleBound, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at hupper
  change max (nu * t / (delta * R))
    (D * (t / (delta * R)) ^ (1 - gamma)⁻¹) < 3 * r at hupper
  have hνratio : t * nu / (R * r) ≤ 3 * delta := by
    have hh := (div_lt_iff₀ (mul_pos hδ hR)).1 ((le_max_left _ _).trans_lt hupper)
    rw [div_le_iff₀ (mul_pos hR hr)]
    convert hh.le using 1 <;> ring
  have hDratio := scale_inviscid_time_ratio hDpos hγ hg1 hδ ht hR hr
    ((le_max_right _ _).trans_lt hupper)
  have hδD : 3 * D ^ gamma * delta ≤ 6 * delta := by
    linarith only [mul_le_mul_of_nonneg_right hD (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hδ.le)]
  have h01 : 0 ≤ t * nu / (R * r) := by positivity
  have h02 : 0 ≤ t * (D * r ^ gamma) / (R * r) := by positivity
  have hsum : (t * nu / (R * r)) ^ 2 + (t * (D * r ^ gamma) / (R * r)) ^ 2 ≤
      (3 * delta) ^ 2 + (6 * delta) ^ 2 :=
    add_le_add (pow_le_pow_left₀ h01 hνratio 2)
      (pow_le_pow_left₀ h02 (hDratio.trans hδD) 2)
  have hmul : 0 ≤ t / (R * r) := by positivity
  have hga :
      t / (R * r) * effectiveDiffusivity nu cstar gamma r =
        Real.sqrt ((t * nu / (R * r)) ^ 2 + (t * (D * r ^ gamma) / (R * r)) ^ 2) := by
    rw [effectiveDiffusivity, ← hsq, ← Real.sqrt_sq hmul, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    ring
  have hbound : Real.sqrt ((3 * delta) ^ 2 + (6 * delta) ^ 2) = 3 * Real.sqrt 5 * delta := by
    rw [show (3 * delta) ^ 2 + (6 * delta) ^ 2 = (3 * delta) ^ 2 * 5 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  calc
    t / lengthTimeScale nu cstar gamma r =
        (t / (R * r) * effectiveDiffusivity nu cstar gamma r) * (R / r) := by
      rw [lengthTimeScale, div_div_eq_mul_div]
      field_simp
    _ ≤ 3 * Real.sqrt 5 * delta * (R / r) :=
      mul_le_mul_of_nonneg_right (hga ▸ hbound ▸ Real.sqrt_le_sqrt hsum) (by positivity)

private theorem scale_auxiliary_lower_cost {nu cstar gamma delta t : ℝ} (m : ℤ)
    (hν : 0 < nu) (hc : 0 < cstar) (hγ : 0 < gamma) (hg1 : gamma < 1)
    (hδ : 0 < delta) (hδ1 : delta ≤ 1) (ht : 0 < t) :
    delta ^ (1 - gamma)⁻¹ * displacementMinScale nu cstar gamma t m ≤
      (3 : ℝ) ^ m / auxiliaryScaleBound nu cstar gamma delta t m := by
  let R := (3 : ℝ) ^ m
  let p := (1 - gamma)⁻¹
  let b₁ := (3 : ℝ) ^ (2 * m) / (nu * t)
  let b₂ := (cstar⁻¹ * gamma) ^ (1 / 2 : ℝ) * (R ^ (2 - gamma) / t) ^ p
  let a₁ := nu * t / (delta * R)
  let a₂ := (cstar * gamma⁻¹) ^ (1 / 2 : ℝ) * (t / (delta * R)) ^ p
  have hR : 0 < R := zpow_pos (by norm_num) m
  have h₁ : 0 < a₁ := by dsimp only [a₁]; positivity
  have h₂ : 0 < a₂ :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
  have hg : 0 < 1 - gamma := sub_pos.mpr hg1
  have hp : 1 ≤ p := (one_le_inv₀ hg).2 (sub_le_self _ hγ.le)
  have hδp : delta ^ p ≤ delta := Real.rpow_le_self_of_le_one hδ.le hδ1 hp
  have hb₁ : 0 ≤ b₁ := by dsimp only [b₁]; positivity
  have hfirst : delta ^ p * b₁ * a₁ ≤ R := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδp hb₁) h₁.le).trans_eq ?_
    dsimp only [a₁, b₁, R]
    rw [two_mul, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    field_simp
  have hconst : (cstar⁻¹ * gamma) ^ (1 / 2 : ℝ) * (cstar * gamma⁻¹) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity), show
      (cstar⁻¹ * gamma) * (cstar * gamma⁻¹) = 1 by field_simp, Real.one_rpow]
  have hpow : ((R ^ (2 - gamma) / t) * (t / (delta * R))) ^ p =
      R * (delta ^ p)⁻¹ := by
    have he : R ^ (2 - gamma) / t * (t / (delta * R)) = R ^ (1 - gamma) / delta := by
      have hRpow : R ^ (2 - gamma) = R ^ (1 - gamma) * R := by
        calc
          _ = R ^ ((1 - gamma) + 1) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hR, Real.rpow_one]
      rw [hRpow]
      field_simp
    rw [he, Real.div_rpow (Real.rpow_nonneg hR.le _) hδ.le, ← Real.rpow_mul hR.le]
    change R ^ ((1 - gamma) * (1 - gamma)⁻¹) / delta ^ p = _
    rw [mul_inv_cancel₀ hg.ne', Real.rpow_one, div_eq_mul_inv]
  have hb₂ : b₂ * a₂ = R * (delta ^ p)⁻¹ := by
    calc
      b₂ * a₂ =
          ((cstar⁻¹ * gamma) ^ (1 / 2 : ℝ) * (cstar * gamma⁻¹) ^ (1 / 2 : ℝ)) *
            ((R ^ (2 - gamma) / t) ^ p * (t / (delta * R)) ^ p) := by
        dsimp only [b₂, a₂]
        ring
      _ = R * (delta ^ p)⁻¹ := by
        rw [hconst, one_mul, ← Real.mul_rpow (by positivity) (by positivity), hpow]
  have hsecond : delta ^ p * b₂ * a₂ ≤ R := by
    rw [mul_assoc, hb₂, mul_comm R, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hδ p).ne', one_mul]
  change delta ^ p * min b₁ b₂ ≤ R / max a₁ a₂
  rw [le_div_iff₀ (lt_of_lt_of_le h₁ (le_max_left _ _)), mul_max_of_nonneg _ _ (by positivity)]
  exact max_le
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
      h₁.le).trans hfirst)
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
      h₂.le).trans hsecond)

/-- Choose the triadic test scale of Step 4. The threshold pays for both
the depth and the minimum ratio of sixteen. -/
theorem exit_scale_choice {nu cstar gamma delta t : ℝ} (m : ℤ) (Y : ℕ)
    (hν : 0 < nu) (hc : 0 < cstar) (hγ : 0 < gamma) (hg1 : gamma < 1)
    (hδ : 0 < delta) (hδ1 : delta ≤ 1 / 4) (ht : 0 < t)
    (hD : (Real.sqrt (cstar / gamma)) ^ gamma ≤ 2)
    (hthreshold : 16 * displacementScale delta gamma Y ≤ displacementMinScale nu cstar gamma t m) :
    ∃ n : ℤ, n ≤ m - (Y : ℤ) ∧
      16 ≤ (3 : ℝ) ^ m / (3 : ℝ) ^ n ∧
      delta ^ (1 - gamma)⁻¹ * displacementMinScale nu cstar gamma t m ≤
        (3 : ℝ) ^ m / (3 : ℝ) ^ n ∧
      t / lengthTimeScale nu cstar gamma ((3 : ℝ) ^ n) ≤
        3 * Real.sqrt 5 * delta * ((3 : ℝ) ^ m / (3 : ℝ) ^ n) := by
  have hδone : delta ≤ 1 := hδ1.trans (by norm_num)
  obtain ⟨n, hlo, hhi⟩ := exists_auxiliaryScale (auxiliaryScaleBound_pos
    (cstar := cstar) (gamma := gamma) hν hδ ht m)
  have hdepth := auxiliaryScale_le_sub_of_displacementScale_le
    hν ht hδ hδone hc hγ hg1 hlo
    ((le_mul_of_one_le_left (displacementScale_pos hδ gamma Y).le (by norm_num)).trans hthreshold)
  have hK := (scale_auxiliary_lower_cost m hν hc hγ hg1 hδ hδone ht).trans
    (div_le_div_of_nonneg_left (zpow_pos (by norm_num : (0 : ℝ) < 3) m).le
      (zpow_pos (by norm_num) n) hlo)
  have hmin : (16 : ℝ) * 3 ^ Y ≤ delta ^ (1 - gamma)⁻¹ *
      displacementMinScale nu cstar gamma t m := by
    calc
      _ = delta ^ (1 - gamma)⁻¹ * (16 * displacementScale delta gamma Y) := by
        rw [displacementScale]
        rw [show delta ^ (1 - gamma)⁻¹ * (16 * (delta ^ (-(1 - gamma)⁻¹) * 3 ^ Y)) =
          (delta ^ (1 - gamma)⁻¹ * delta ^ (-(1 - gamma)⁻¹)) * (16 * 3 ^ Y) by ring,
          ← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hthreshold (Real.rpow_nonneg hδ.le _)
  have hY : (1 : ℝ) ≤ 3 ^ Y := one_le_pow₀ (by norm_num)
  refine ⟨n, hdepth, ?_, hK, exit_scale_laplace_cost hν hc hγ hg1 hδ ht hD ?_⟩
  · have hy := mul_le_mul_of_nonneg_left hY (by norm_num : (0 : ℝ) ≤ 16)
    rw [mul_one] at hy
    exact hy.trans (hmin.trans hK)
  · simpa only [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm] using hhi

open Filter Topology Set in
private theorem scale_inviscid_amplitude_small (cstar : ℝ) (hc : 0 < cstar) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
      Real.sqrt (cstar / gamma) ^ gamma ≤ 2 := by
  have hid : Tendsto (fun gamma : ℝ => gamma) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlog : Tendsto (fun gamma : ℝ => Real.log gamma * gamma) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hlim : Tendsto (fun gamma : ℝ => (Real.log cstar * gamma - Real.log gamma * gamma) / 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, sub_zero, zero_div] using ((hid.const_mul (Real.log cstar)).sub hlog).div_const 2
  have hnear : {gamma : ℝ | (Real.log cstar * gamma - Real.log gamma * gamma) / 2 < Real.log 2}
      ∈ 𝓝[>] 0 := hlim.eventually (gt_mem_nhds (Real.log_pos (by norm_num)))
  obtain ⟨g, hg, hsubset⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  refine ⟨g, hg, fun gamma hgamma hgamma0 => ?_⟩
  have h := hsubset ⟨hgamma, hgamma0⟩
  rw [Real.rpow_def_of_pos (Real.sqrt_pos.2 (div_pos hc hgamma)),
    Real.log_sqrt (div_nonneg hc.le hgamma.le), Real.log_div hc.ne' hgamma.ne']
  conv_rhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  calc
    (Real.log cstar - Real.log gamma) / 2 * gamma =
        (Real.log cstar * gamma - Real.log gamma * gamma) / 2 := by ring
    _ ≤ Real.log 2 := h.le

/-- Fix the amplitude window before selecting the time budget. Within that
window, the scale selection has the paper's threshold of sixteen and cost
at most half the exponential decay rate. -/
theorem exit_scale_parameters (cstar : ℝ) (hc : 0 < cstar) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ ce : ℝ, 0 < ce →
        ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 4 ∧
          ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
          ∀ nu t : ℝ, 0 < nu → 0 < t → ∀ (m : ℤ) (Y : ℕ),
          16 * displacementScale delta gamma Y ≤ displacementMinScale nu cstar gamma t m →
          ∃ n : ℤ, n ≤ m - (Y : ℤ) ∧
            16 ≤ (3 : ℝ) ^ m / (3 : ℝ) ^ n ∧
            delta ^ (2 : ℕ) * displacementMinScale nu cstar gamma t m ≤
              (3 : ℝ) ^ m / (3 : ℝ) ^ n ∧
            t / lengthTimeScale nu cstar gamma ((3 : ℝ) ^ n) ≤
              ce / 2 * ((3 : ℝ) ^ m / (3 : ℝ) ^ n) := by
  obtain ⟨g, hg, hD⟩ := scale_inviscid_amplitude_small cstar hc
  refine ⟨min g (1 / 32), lt_min hg (by norm_num), min_le_right _ _, ?_⟩
  intro ce hce
  let delta := min (1 / 4) ((ce / 2) / (3 * Real.sqrt 5))
  have hsqrt : 0 < 3 * Real.sqrt 5 := by positivity
  have hδ : 0 < delta := lt_min (by norm_num) (div_pos (by positivity) hsqrt)
  have hδ1 : delta ≤ 1 / 4 := min_le_left _ _
  have hδce : 3 * Real.sqrt 5 * delta ≤ ce / 2 := by
    rw [mul_comm, ← le_div_iff₀ hsqrt]
    exact min_le_right _ _
  refine ⟨delta, hδ, hδ1, ?_⟩
  intro gamma hγ hγ0 nu t hν ht m Y hthreshold
  have hγ32 := hγ0.trans (min_le_right g (1 / 32))
  have hg1 : gamma < 1 := by linarith only [hγ32]
  obtain ⟨n, hn, h16, hmin, htime⟩ := exit_scale_choice m Y hν hc hγ hg1 hδ hδ1 ht
    (hD gamma hγ (hγ0.trans (min_le_left _ _))) hthreshold
  have hpow : (1 - gamma)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (sub_pos.mpr hg1)]
    linarith only [hγ32]
  have hδpow : delta ^ (2 : ℕ) ≤ delta ^ (1 - gamma)⁻¹ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hδ (hδ1.trans (by norm_num)) (by exact_mod_cast hpow)
  have hb : 0 ≤ displacementMinScale nu cstar gamma t m := by
    unfold displacementMinScale
    positivity
  exact ⟨n, hn, h16, (mul_le_mul_of_nonneg_right hδpow hb).trans hmin,
    htime.trans (mul_le_mul_of_nonneg_right hδce (by positivity))⟩

end SpontaneousStochasticity.Goodexit
