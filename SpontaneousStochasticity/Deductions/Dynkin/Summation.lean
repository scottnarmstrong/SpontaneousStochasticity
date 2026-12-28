module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Summing uniform small-time errors along equal partitions -/

public section

namespace SpontaneousStochasticity.Deductions.Dynkin

open MeasureTheory Set

noncomputable section

/-- Uniform errors that are little-o of the step disappear when summed
over equal subdivisions of a compact interval. -/
theorem sum_uniform_increments {F G : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hG : Continuous G)
    (hstep : ∀ ε > 0, ∃ δ > 0, ∀ s ≥ 0, ∀ q > 0, q < δ →
      ‖F (s + q) - F s - q * G s‖ ≤ ε * q) :
    F T - F 0 = ∫ s in (0 : ℝ)..T, G s := by
  by_cases hz : T = 0
  · simp [hz]
  have hT' : 0 < T := lt_of_le_of_ne hT (Ne.symm hz)
  let P (s : ℝ) := ∫ r in (0 : ℝ)..s, G r
  let D (s : ℝ) := F s - P s
  suffices hh : D T - D 0 = 0 by
    dsimp [D, P] at hh
    simp only [intervalIntegral.integral_same, sub_zero] at hh
    linarith
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε / (2 * T)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hδstep⟩ := hstep η hη
  obtain ⟨δ', hδ', hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hG.continuousOn) η hη
  let b := min δ δ'
  have hb : 0 < b := lt_min hδ hδ'
  obtain ⟨n, hn⟩ := exists_nat_gt (T / b)
  have hn' : 0 < (n : ℝ) := (div_pos hT' hb).trans hn
  let q := T / (n : ℝ)
  have hq : 0 < q := div_pos hT' hn'
  have hqb : q < b := (div_lt_iff₀ hn').mpr
    (by simpa only [mul_comm] using (div_lt_iff₀ hb).mp hn)
  have hqδ : q < δ := hqb.trans_le (min_le_left _ _)
  have hqδ' : q < δ' := hqb.trans_le (min_le_right _ _)
  have htotal : (n : ℝ) * q = T := by
    dsimp [q]
    field_simp
  have hP (s : ℝ) (hs : 0 ≤ s) (hS : s + q ≤ T) :
      ‖P (s + q) - P s - q * G s‖ ≤ η * q := by
    have he : P (s + q) - P s - q * G s =
        ∫ r in s..s + q, (G r - G s) := by
      rw [intervalIntegral.integral_sub (hG.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, show s + q - s = q by ring]
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hG.intervalIntegrable 0 s) (hG.intervalIntegrable s (s + q))
      dsimp [P]
      linarith
    rw [he]
    have hsq : s ≤ s + q := le_add_of_nonneg_right hq.le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := s) (b := s + q) (C := η) (f := fun r => G r - G s) (fun r hr => by
        rw [uIoc_of_le hsq] at hr
        have hrs : dist r s < δ' := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
          linarith [hr.2]
        have hr' : r ∈ Icc 0 T := ⟨hs.trans hr.1.le, hr.2.trans hS⟩
        have hs' : s ∈ Icc 0 T := ⟨hs, hsq.trans hS⟩
        exact (by simpa only [dist_eq_norm] using (hu r hr' s hs' hrs).le))
    simpa [abs_of_nonneg hq.le] using hnorm
  have hD (s : ℝ) (hs : 0 ≤ s) (hS : s + q ≤ T) :
      ‖D (s + q) - D s‖ ≤ 2 * η * q := by
    have he : D (s + q) - D s =
        (F (s + q) - F s - q * G s) - (P (s + q) - P s - q * G s) := by
      dsimp [D]
      ring
    rw [he]
    calc
      _ ≤ ‖F (s + q) - F s - q * G s‖ + ‖P (s + q) - P s - q * G s‖ := norm_sub_le _ _
      _ ≤ η * q + η * q := add_le_add (hδstep s hs q hq hqδ) (hP s hs hS)
      _ = _ := by ring
  have hsum (k : ℕ) (hk : k ≤ n) :
      ‖D ((k : ℝ) * q) - D 0‖ ≤ (k : ℝ) * (2 * η * q) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ n := (Nat.le_succ k).trans hk
      have hS : (k : ℝ) * q + q ≤ T := by
        calc
          _ = ((k + 1 : ℕ) : ℝ) * q := by push_cast; ring
          _ ≤ (n : ℝ) * q := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hq.le
          _ = T := htotal
      rw [Nat.cast_succ, add_mul, one_mul]
      calc
        _ ≤ ‖D ((k : ℝ) * q + q) - D ((k : ℝ) * q)‖ +
            ‖D ((k : ℝ) * q) - D 0‖ := by
          rw [← sub_add_sub_cancel (D ((k : ℝ) * q + q)) (D ((k : ℝ) * q)) (D 0)]
          exact norm_add_le _ _
        _ ≤ 2 * η * q + (k : ℝ) * (2 * η * q) :=
          add_le_add (hD _ (mul_nonneg (Nat.cast_nonneg _) hq.le) hS) (ih hk')
        _ = _ := by ring
  have hfinal := hsum n le_rfl
  rw [htotal] at hfinal
  calc
    ‖D T - D 0‖ ≤ (n : ℝ) * (2 * η * q) := hfinal
    _ = 2 * η * T := by rw [← htotal]; ring
    _ = 0 + ε := by rw [zero_add]; dsimp [η]; field_simp

end

end SpontaneousStochasticity.Deductions.Dynkin
