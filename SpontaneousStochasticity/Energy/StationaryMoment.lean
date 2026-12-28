module

public import SpontaneousStochasticity.Interfaces.Energy
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Squared normalized energies and their stationary moments -/

public section

namespace SpontaneousStochasticity.Energy

open Algsuperdiff.Section4.Support Homogenization MeasureTheory
open scoped ENNReal

private theorem hilbert_blockGradientRealization {d : ℕ}
    {P : ProbabilityMeasure (ShellSequence d)} (e : Vec d) (F : Lp (HilbertVec d) 2 P.toMeasure)
    (ω : ShellSequence d) (x : Vec d) :
    HilbertVec.ofVec (Interfaces.Energy.blockGradientRealization e F ω x) =
      HilbertVec.ofVec e + Grad.shellRealization (F : ShellSequence d → HilbertVec d) ω x := by
  change HilbertVec.ofVec (e + (Grad.shellRealization
    (F : ShellSequence d → HilbertVec d) ω x).toVec) = _
  rw [show ∀ a b : Vec d, HilbertVec.ofVec (a + b) =
    HilbertVec.ofVec a + HilbertVec.ofVec b from (HilbertVec.ofVecL d).map_add]

private theorem energy_average_nonneg {d : ℕ} (Q : Set (Vec d))
    {f : Vec d → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ volumeAverage Q f :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg hf)

/-- Squaring the normalized energy gives the stationary spatial average
of the squared affine gradient, with its single factor of ν/σ. -/
theorem block_normalized_energy_sq {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {ν σ : ℝ} (hνσ : 0 ≤ ν / σ) (Q : Set (Vec d)) (e : Vec d)
    (F : Lp (HilbertVec d) 2 P.toMeasure) (ω : ShellSequence d) :
    (Interfaces.Energy.blockNormalizedEnergy ν σ Q
      (Interfaces.Energy.blockGradientRealization e F ω)) ^ 2 =
      (ν / σ) * volumeAverage Q (fun x =>
        ‖HilbertVec.ofVec e + Grad.shellRealization (F : ShellSequence d → HilbertVec d) ω x‖ ^ 2) := by
  unfold Interfaces.Common.blockNormalizedEnergy normalizedL2On
  simp_rw [hilbert_blockGradientRealization]
  rw [mul_pow, Real.sq_sqrt hνσ, Real.sq_sqrt (energy_average_nonneg _ (fun _ => sq_nonneg _))]

private theorem block_square_integrable_prod {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (e : Vec d) (F : Lp (HilbertVec d) 2 P.toMeasure) (Q : Set (Vec d)) (hQ : volume Q < ∞) :
    Integrable (fun p : ShellSequence d × Vec d =>
      ‖HilbertVec.ofVec e + Grad.shellRealization (F : ShellSequence d → HilbertVec d) p.1 p.2‖ ^ 2)
      (P.toMeasure.prod (volume.restrict Q)) := by
  let η : Measure (Vec d) := volume.restrict Q
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr hQ.ne
  let g (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  have hg : MemLp g 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  have he := Grad.memLp_shellRealization hg hP η
  exact (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).1 he

/-- A finite spatial window gives an a.e. measurable normalized energy
observable, even before its higher moments have been established. -/
theorem block_normalized_energy_aestronglyMeasurable {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν σ : ℝ) (Q : Set (Vec d)) (hQ : volume Q < ∞) (e : Vec d)
    (F : Lp (HilbertVec d) 2 P.toMeasure) :
    AEStronglyMeasurable (fun ω => Interfaces.Energy.blockNormalizedEnergy ν σ Q
      (Interfaces.Energy.blockGradientRealization e F ω)) P.toMeasure := by
  have hf := ((block_square_integrable_prod hP e F Q hQ).integral_prod_left.const_mul
    (volume Q).toReal⁻¹).aestronglyMeasurable
  simp only [Interfaces.Common.blockNormalizedEnergy, normalizedL2On,
    hilbert_blockGradientRealization, volumeAverage]
  exact ((Real.continuous_sqrt.comp_aestronglyMeasurable hf).const_mul _)

/-- At the top cube an order-128 bound on the sum of squared
energies bounds each order-256 energy moment. -/
theorem block_top_energy_of_square_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D Dt : Ω → ℝ) (hD : AEStronglyMeasurable D μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hfixed : eLpNorm (fun ω => D ω ^ 2 + Dt ω ^ 2) 128 μ ≤ ENNReal.ofReal C) :
    MemLp D 256 μ ∧ eLpNorm D 256 μ ≤ ENNReal.ofReal (Real.sqrt C) := by
  have hm : AEStronglyMeasurable (fun ω => ‖D ω‖ ^ (2 : ℝ)) μ :=
    (Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable hD.norm
  have hae : ∀ᵐ ω ∂μ, ‖(‖D ω‖ ^ (2 : ℝ))‖ ≤ D ω ^ 2 + Dt ω ^ 2 := by
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.rpow_two,
      Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have he := (eLpNorm_mono_ae_real (p := 128) hm hae).trans hfixed
  rw [eLpNorm_norm_rpow D hD (by norm_num : (0 : ℝ) < 2),
    show (128 : ℝ≥0∞) * ENNReal.ofReal 2 = 256 by norm_num] at he
  have hs := ENNReal.rpow_le_rpow he (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hC (by norm_num), ← Real.sqrt_eq_rpow] at hs
  exact ⟨memLp_iff.mpr (hs.trans_lt ENNReal.ofReal_lt_top), hs⟩

end SpontaneousStochasticity.Energy
