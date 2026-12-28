module

public import SpontaneousStochasticity.Fixed.EnergyTiling
public import SpontaneousStochasticity.Fixed.DepthMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport

/-! # The energy moment bound from the base estimate and the depth tail -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Filter
open scoped ENNReal

/-- A stationary nonnegative energy density with the depth bound on its
base integral has all the normalized moments above the cutoff. The factor
two accounts for the upper comparison of reference diffusivities. -/
theorem fixed_stationary_energy_moments_of_depth (d : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (CE : ℝ) (hCE : 0 < CE) (p : ℝ) (hp : 1 ≤ p) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d gamma cstar P)
        {f : ShellSequence d → ℝ} (_hf : Integrable f P.toMeasure) (_hf₀ : ∀ ω, 0 ≤ f ω)
        (r : ℤ) {ν s sm : ℝ} (_hν : 0 < ν) (_hs : 0 < s) (_hsm : 0 < sm) (_hcomp : s ≤ 2 * sm)
        (X : ShellSequence d → ℕ∞) (_hX : Measurable X),
        (∀ k : ℕ, P.toMeasure {ω | (k : ℕ∞) < X ω} ≤
          ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ))))) →
        (∀ᵐ ω ∂P.toMeasure, ν * volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ r))
            (Grad.shellRealization f ω) ≤ CE * (3 : ℝ) ^ (d * (X ω).toNat) * s) →
        ∀ (z : Vec d) (n : ℤ), r ≤ n →
          eLpNorm (fun ω => (ν / sm) * volumeAverage (openCube z ((3 : ℝ) ^ n))
            (Grad.shellRealization f ω)) (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB, hdepth⟩ := fixed_depth_rpow_moment hc hC (d : ℝ) (zero_lt_one.trans_le hp)
  refine ⟨2 * CE * B, by positivity, ?_⟩
  intro gamma cstar P hP f hf hf₀ r ν s sm hν hs hsm hcomp X hX htail hbase z n hn
  let f' (ω : ShellSequence d) := (ν / sm) * f ω
  have hf' : Integrable f' P.toMeasure := hf.const_mul _
  have hom (Q : Set (Vec d)) (ω : ShellSequence d) :
      volumeAverage Q (Grad.shellRealization f' ω) =
        (ν / sm) * volumeAverage Q (Grad.shellRealization f ω) := by
    change volumeAverage Q (fun x => (ν / sm) * Grad.shellRealization f ω x) = _
    exact volumeAverage_smul _ _ _
  simp_rw [← hom]
  apply fixed_stationary_average_moment_of_base hP hf' _ r _ z n hn
  · simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let Y (ω : ShellSequence d) := volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ r))
    (Grad.shellRealization f' ω)
  let W (ω : ShellSequence d) := (3 : ℝ) ^ ((d : ℝ) * ((X ω).toNat : ℝ))
  have hY₀ (ω : ShellSequence d) : 0 ≤ Y ω := by
    unfold Y volumeAverage
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg (fun _ => mul_nonneg (div_nonneg hν.le hsm.le) (hf₀ _)))
  have he (ω : ShellSequence d) : (3 : ℝ) ^ (d * (X ω).toNat) = W ω := by
    simp only [W, ← Real.rpow_natCast, Nat.cast_mul]
  have hY : Integrable Y P.toMeasure := by
    have hQ : openCube (0 : Vec d) ((3 : ℝ) ^ r) =
        openCubeSet (originCube d r) := by
      rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, translateSet_zero]
    simpa only [Y, hQ] using Grad.shell_integrable_volumeAverage hP hf' (originCube d r)
  calc
    _ ≤ eLpNorm ((2 * CE) • W) (ENNReal.ofReal p) P.toMeasure := by
      apply eLpNorm_mono_ae_real hY.aestronglyMeasurable
      filter_upwards [hbase] with ω hω
      rw [Real.norm_of_nonneg (hY₀ ω), he] at *
      change Y ω ≤ (2 * CE) * W ω
      dsimp only [Y]
      rw [hom]
      have h := mul_le_mul_of_nonneg_right hω (inv_nonneg.mpr hsm.le)
      calc
        _ ≤ CE * W ω * s * sm⁻¹ := by
          rw [div_eq_mul_inv]
          exact (le_of_eq (by ring)).trans h
        _ ≤ _ := by
          have hratio : s * sm⁻¹ ≤ 2 := (div_le_iff₀ hsm).2 hcomp
          have hW : 0 ≤ W ω := Real.rpow_nonneg (by norm_num) _
          rw [mul_assoc, show (2 * CE) * W ω = (CE * W ω) * 2 by ring]
          exact mul_le_mul_of_nonneg_left hratio (mul_nonneg hCE.le hW)
    _ = ‖(2 * CE : ℝ)‖ₑ * eLpNorm W (ENNReal.ofReal p) P.toMeasure := eLpNorm_const_smul _ _ _ _
    _ ≤ _ := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * CE),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * CE)]
      exact mul_le_mul_right (hdepth P.toMeasure X hX htail) _

end SpontaneousStochasticity.Fixed
