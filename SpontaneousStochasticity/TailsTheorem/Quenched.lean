module

public import SpontaneousStochasticity.TailsTheorem.Scale
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The eventual quenched estimate at each start on the common event -/

public section

namespace SpontaneousStochasticity.TailsTheorem

open Filter Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal

private theorem tails_mem_inner_cube_eventually {d : ℕ} (x : Vec d) :
    ∃ M : ℤ, ∀ m : ℤ, M ≤ m → x ∈ openCube 0 ((3 : ℝ) ^ (m - 1)) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * ‖x‖) (by norm_num : (1 : ℝ) < 3)
  refine ⟨(N : ℤ) + 1, fun m hm => ?_⟩
  rw [Classical.openCube_eq_supBall 0 (zpow_pos (by norm_num) _), Metric.mem_ball,
    dist_zero_right]
  have hscale : (3 : ℝ) ^ (N : ℤ) ≤ (3 : ℝ) ^ (m - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [zpow_natCast] at hscale
  linarith only [hN, hscale]

private theorem tails_log_le_triadic (m : ℤ) (hm : 0 ≤ m) :
    Real.log (2 + m.natAbs) ≤ (3 : ℝ) ^ m := by
  have h : m.natAbs < 3 ^ m.natAbs := Nat.lt_pow_self (by decide)
  have hc : (m.natAbs : ℝ) + 1 ≤ (3 : ℝ) ^ m.natAbs := by
    exact_mod_cast h
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + m.natAbs by positivity)
  have he : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm
  rw [show (3 : ℝ) ^ m = (3 : ℝ) ^ m.natAbs by rw [← zpow_natCast, he]]
  linarith only [hlog, hc]

theorem tails_log_probability {p : ℝ≥0∞} {r q c : ℝ} (hr : 0 < r)
    (hp : p ≤ ENNReal.ofReal (Real.exp (-c * r ^ q))) :
    ((r ^ (-q) : ℝ) : EReal) * ENNReal.log p ≤ ((-c) : EReal) := by
  have hlog := ENNReal.log_monotone hp
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
  have hmono : ((r ^ (-q) : ℝ) : EReal) * ENNReal.log p ≤
      ((r ^ (-q) : ℝ) : EReal) * ((-c * r ^ q : ℝ) : EReal) :=
    mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (Real.rpow_nonneg hr.le _))
  refine hmono.trans_eq ?_
  rw [← EReal.coe_mul]
  congr 1
  calc
    r ^ (-q) * (-c * r ^ q) = -c * (r ^ (-q) * r ^ q) := by ring
    _ = _ := by rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]

/-- At each start and time, the triadic cube eventually contains the start and
the stretched-exponential scale dominates the logarithmic threshold. -/
theorem tails_quenched_scale_eventually {d : ℕ} (hd : 2 ≤ d) {gamma cstar a : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (ha : 0 < a) {S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞} {j : ShellSequence d}
    (hlog : Interfaces.Event.limitThresholdLogBound a S j)
    (x : Vec d) (t : ℝ≥0) (ht : 0 < t) :
    let q := (2 - gamma) / (1 - gamma)
    let k := min 1 (Real.sqrt cstar) * (1 / (3 * Real.sqrt d)) ^ (3 : ℝ)
    ∀ᶠ r : ℝ in atTop, 0 < r ∧ ∃ m : ℤ,
      Real.sqrt d * (3 : ℝ) ^ m ≤ r * inviscidSpreadingLength hg hcstar t ∧
      x ∈ openCube 0 ((3 : ℝ) ^ (m - 1)) ∧
      k * r ^ q ≤ Interfaces.Exitlimit.inviscidExitExponent cstar gamma m t ∧
      Interfaces.Event.limitThresholdLiminf S m j <
        ENNReal.ofReal (Interfaces.Exitlimit.inviscidExitExponent cstar gamma m t) := by
  intro q k
  let R := inviscidSpreadingLength hg hcstar t
  let sd := Real.sqrt (d : ℝ)
  have hR : 0 < R := tails_spreading_length_pos hg hcstar ht
  have hs : 0 < sd := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  have hk : 0 < k := mul_pos (lt_min zero_lt_one (Real.sqrt_pos.mpr hcstar))
    (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨n, hn⟩ := hlog
  obtain ⟨M, hM⟩ := tails_mem_inner_cube_eventually x
  let N := max M (n.val : ℤ)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (3 * (sd * (3 : ℝ) ^ N) / R),
    eventually_gt_atTop (a * R / sd / k)] with r hr hcube hrate
  have hr' : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨m, hm, hm', hb, _⟩ := tails_triadic_scale hd hg hcstar ht hr'
  have hmN : N ≤ m := by
    apply (zpow_le_zpow_iff_right₀ (show (1 : ℝ) < 3 by norm_num)).mp
    have H := (div_le_iff₀ hR).mp hcube
    have H' := H.trans_lt hm'
    exact (lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left H' (by norm_num)) hs.le).le
  have hm0 : 0 ≤ m := (Int.natCast_nonneg n.val).trans ((le_max_right M _).trans hmN)
  have hmn : n.val ≤ m.natAbs := by
    have h := (le_max_right M (n.val : ℤ)).trans hmN
    rw [← Int.natAbs_of_nonneg hm0] at h
    exact_mod_cast h
  have hlogr : Real.log (2 + m.natAbs) ≤ r * R / sd :=
    (tails_log_le_triadic m hm0).trans ((le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hm))
  have hrate' : a * Real.log (2 + m.natAbs) <
      Interfaces.Exitlimit.inviscidExitExponent cstar gamma m t := by
    have hq : r ^ (2 : ℝ) ≤ r ^ q :=
      Real.rpow_le_rpow_of_exponent_le hr (tails_exponent_bounds hg).1
    calc
      a * Real.log (2 + m.natAbs) ≤ a * (r * R / sd) := mul_le_mul_of_nonneg_left hlogr ha.le
      _ = (a * R / sd) * r := by ring
      _ < (k * r) * r := by
        have h := (div_lt_iff₀ hk).mp hrate
        exact mul_lt_mul_of_pos_right (by simpa only [mul_comm] using h) hr'
      _ = k * r ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
      _ ≤ k * r ^ q := mul_le_mul_of_nonneg_left hq hk.le
      _ ≤ _ := hb
  have hbpos := (mul_pos hk (Real.rpow_pos_of_pos hr' q)).trans_le hb
  have htrigger := (hn m hmn).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hbpos).mpr hrate')
  exact ⟨hr', m, hm, hM m ((le_max_left _ _).trans hmN), hb, htrigger⟩

end SpontaneousStochasticity.TailsTheorem
