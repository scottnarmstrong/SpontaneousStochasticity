module

public import SpontaneousStochasticity.Viscous.Exist.Occupation
import MarkovProcess.Path.ExitTimeShift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Splitting discounted occupation at a finite inner exit -/

public section

namespace SpontaneousStochasticity.Killedlimit

open Homogenization MarkovProcess MeasureTheory Set Viscous
open scoped ENNReal NNReal

private theorem occupation_eq_interval {d : ℕ} (Q : Set (Vec d))
    (lam : ℝ) (F : Vec d → ℝ) (w : ContinuousPath (Vec d)) {t : ℝ≥0}
    (ht : ContinuousPath.exitTime Q w = (t : ℝ≥0∞)) :
    occupationIntegral Q lam F w =
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-lam * s) * F (w (Real.toNNReal s)) := by
  rw [occupationIntegral, ht, intervalIntegral.integral_of_le t.coe_nonneg]
  have hs : {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < (t : ℝ≥0∞)} = Ico 0 (t : ℝ) := by
    ext s
    constructor
    · rintro ⟨hs, hst⟩
      rw [ENNReal.ofReal_eq_coe_nnreal hs, ENNReal.coe_lt_coe] at hst
      exact ⟨hs, hst⟩
    · rintro ⟨hs, hst⟩
      refine ⟨hs, ?_⟩
      rwa [ENNReal.ofReal_eq_coe_nnreal hs, ENNReal.coe_lt_coe]
  rw [hs, Measure.restrict_congr_set Ico_ae_eq_Ioc]

/-- A finite inner exit strictly before a finite outer exit splits the outer integral into
the inner occupation and the discounted outer occupation of the shifted path.
The formula also holds with zero discount. -/
theorem killedlimit_occupation_split {d : ℕ} {U Q : Set (Vec d)} {lam : ℝ}
    (F : ContinuousMap (Vec d) ℝ) (w : ContinuousPath (Vec d))
    (hfin : ContinuousPath.exitTime Q w ≠ ⊤)
    (hlt : ContinuousPath.exitTime U w < ContinuousPath.exitTime Q w) :
    let τ := (ContinuousPath.exitTime U w).toNNReal
    occupationIntegral Q lam F w = occupationIntegral U lam F w +
      Real.exp (-lam * (τ : ℝ)) * occupationIntegral Q lam F (ContinuousPath.shift τ w) := by
  let a := (ContinuousPath.exitTime U w).toNNReal
  let b := (ContinuousPath.exitTime Q (ContinuousPath.shift a w)).toNNReal
  have ha : ContinuousPath.exitTime U w = (a : ℝ≥0∞) := (ENNReal.coe_toNNReal hlt.ne_top).symm
  have hsum : ContinuousPath.exitTime Q (ContinuousPath.shift a w) + (a : ℝ≥0∞) =
      ContinuousPath.exitTime Q w := ContinuousPath.exitTime_shift_add Q w a (ha ▸ hlt)
  have hb : ContinuousPath.exitTime Q (ContinuousPath.shift a w) = (b : ℝ≥0∞) := by
    refine (ENNReal.coe_toNNReal ?_).symm
    intro ht
    rw [ht, top_add] at hsum
    exact hfin hsum.symm
  have hab : ContinuousPath.exitTime Q w = ((b + a : ℝ≥0) : ℝ≥0∞) := by
    rw [← hsum, hb, ENNReal.coe_add]
  dsimp only
  rw [occupation_eq_interval Q lam F w hab, occupation_eq_interval U lam F w ha,
    occupation_eq_interval Q lam F _ hb]
  let g : ℝ → ℝ := fun s => Real.exp (-lam * s) * F (w (Real.toNNReal s))
  have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (F.continuous.comp (w.continuous.comp continuous_real_toNNReal))
  change (∫ s in (0 : ℝ)..((b : ℝ) + (a : ℝ)), g s) =
    (∫ s in (0 : ℝ)..(a : ℝ), g s) + Real.exp (-lam * (a : ℝ)) *
      ∫ s in (0 : ℝ)..(b : ℝ), Real.exp (-lam * s) *
        F (ContinuousPath.shift a w (Real.toNNReal s))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 a) (hg.intervalIntegrable a ((b : ℝ) + a))]
  congr 1
  have htrans := intervalIntegral.integral_comp_add_right
    (f := g) (a := 0) (b := (b : ℝ)) (a : ℝ)
  rw [zero_add] at htrans
  rw [← htrans, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs₀ : 0 ≤ s := (mem_Icc.mp (by simpa only [uIcc_of_le b.coe_nonneg] using hs)).1
  dsimp only [g]
  rw [ContinuousPath.shift_apply, Real.toNNReal_add hs₀ a.coe_nonneg,
    Real.toNNReal_of_nonneg a.coe_nonneg]
  change Real.exp (-lam * (s + (a : ℝ))) * F (w (Real.toNNReal s + a)) =
    Real.exp (-lam * (a : ℝ)) * (Real.exp (-lam * s) * F (w (a + Real.toNNReal s)))
  rw [add_comm (Real.toNNReal s) a]
  rw [show -lam * (s + (a : ℝ)) = -lam * (a : ℝ) + -lam * s by ring, Real.exp_add, mul_assoc]

end SpontaneousStochasticity.Killedlimit
