module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
public import SpontaneousStochasticity.Deductions.Slopes.AffineInputs
public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Fixed.Depth
import SpontaneousStochasticity.Deductions.Slopes.StationaryBounds
import SpontaneousStochasticity.Deductions.Slopes.Dirichlet
import SpontaneousStochasticity.Fixed.StationaryCorrector
import SpontaneousStochasticity.Fixed.CorrectorMoments
import SpontaneousStochasticity.Fixed.DepthMoments
import SpontaneousStochasticity.Fixed.DepthCharacterization
import SpontaneousStochasticity.Fixed.DefectMeasurability
import SpontaneousStochasticity.Defect.DefectMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Stationary and affine corrector moments at every larger scale -/

public section

namespace SpontaneousStochasticity.Deductions.Slopes

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section4.Support Homogenization MeasureTheory Grad Interfaces.Fixed Fixed BlockExpansion
open scoped ENNReal

private theorem fixed_stationary_oscillation_moment {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {p α C B : ℝ} (hC : 0 ≤ C) (r n : ℤ)
    (X : ShellSequence d → ℕ∞) {φ : ShellSequence d → Vec d → ℝ}
    (hm : AEStronglyMeasurable (fun ω => Classical.normalizedCubeOscillation
      (openCube (0 : Vec d) ((3 : ℝ) ^ n)) (φ ω)) P.toMeasure)
    (hpath : ∀ᵐ ω ∂P.toMeasure, (3 : ℝ) ^ (-n) * Classical.normalizedCubeOscillation
      (openCube (0 : Vec d) ((3 : ℝ) ^ n)) (φ ω) ≤
        C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((X ω).toNat : ℝ)) * (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ)))
    (hB : eLpNorm (fun ω => (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((X ω).toNat : ℝ)))
      (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => (3 : ℝ) ^ (-n) * Classical.normalizedCubeOscillation
      (openCube (0 : Vec d) ((3 : ℝ) ^ n)) (φ ω)) (ENNReal.ofReal p) P.toMeasure ≤
      ENNReal.ofReal (C * B * (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ))) := by
  let t := (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ))
  have ht : 0 ≤ t := by positivity
  calc
    _ ≤ eLpNorm ((C * t) • (fun ω => (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((X ω).toNat : ℝ))))
        (ENNReal.ofReal p) P.toMeasure := by
      apply eLpNorm_mono_ae_real (aestronglyMeasurable_const.mul hm)
      filter_upwards [hpath] with ω hω
      simp only [Pi.mul_apply]
      have hnonneg : 0 ≤ Classical.normalizedCubeOscillation (openCube 0 ((3 : ℝ) ^ n)) (φ ω) :=
        normalizedL2On_nonneg _ _
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnonneg)]
      simpa only [Pi.smul_apply, smul_eq_mul, t, mul_right_comm C] using hω
    _ ≤ _ := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hC ht),
        mul_right_comm C B, ENNReal.ofReal_mul (mul_nonneg hC ht)]
      exact mul_le_mul_right hB _

/-- Two defect moments and the depth tail control the two terms in the
normalized corrector size at the same decay exponent. The testing
threshold can be decreased before taking the depth. -/
theorem exists_corrector_moments_at (htest : fluxTestStmt) (hlocal : AffineExcessInput)
    (hdir : AffineDirichletInput) (d : ℕ) [NeZero d] {α : ℝ} (hα : 0 < α) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {c D : ℝ}, 0 < c → 0 ≤ D →
      ∀ p : ℝ, 1 ≤ p → ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∃ Cp : ℝ, 0 < Cp ∧ ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (_hP : ShellLaw d γ cstar P)
        {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
        (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
        (ν s : {v : ℝ // 0 < v}) (δ : ℝ), δ ≤ δ₀ →
        let Y (j : ℤ) := Interfaces.Defect.fixedCutoffDefect (Defect.finiteRangeCoeffFamily hκ ν) s j 0
        let X (ω : ShellSequence d) := fixedCutoffDepth r α δ (fun j => Y j ω)
        (∀ k : ℕ, P.toMeasure {ω | (k : ℕ∞) < X ω} ≤
          ENNReal.ofReal (D * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ))))) →
        (∀ n : ℤ, r ≤ n → eLpNorm (Y n) (ENNReal.ofReal p) P.toMeasure ≤
          ENNReal.ofReal (A * (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ)))) →
        (∀ n : ℤ, r ≤ n → eLpNorm (Y n) (ENNReal.ofReal (2 * p)) P.toMeasure ≤
          ENNReal.ofReal (B * (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ)))) →
        fixedCutoffCorrectorDecayAt (P := P) ν κ r α p Cp := by
  obtain ⟨δ₀, _, CO, hδ₀, _, hCO, Hosc⟩ := exists_stationary_bounds htest hlocal d hα
  obtain ⟨CD, hCD, Hdir⟩ := exists_dirichlet_observable_bound hdir d
  refine ⟨δ₀, hδ₀, ?_⟩
  intro c D hc hD p hp A B hA hB
  obtain ⟨K, hK, Hmoment⟩ := fixed_depth_rpow_moment hc hD (1 + (d : ℝ) / 2)
    (zero_lt_one.trans_le hp)
  refine ⟨CO * K + CD * (A + B ^ 2), by positivity, ?_⟩
  intro γ cstar P hP κ r hκ ν s δ hδ Y X htail hY₁ hY₂ e he n hn F hF φ w hw
  have hY (j : ℤ) : Measurable (Y j) :=
    (measurable_fixed_finiteRange_defect hκ ν (originCube d j) (by norm_num) s.1).comp
      (ShellField.measurable_translateSequence 0)
  have hX : Measurable X := measurable_fixedCutoffDepth r α δ _ hY
  have hfin := ae_fixed_depth_finite P.toMeasure X hc htail
  have hφ := hw.mono fun _ h => h.1
  have hw' := hw.mono fun _ h => h.2
  have hφm := fixed_stationary_oscillation_aestronglyMeasurable F n φ hφ
  have hφpath := Hosc (ι := Unit) hP (r := r) (fun _ => hκ) ν s (fun _ => e)
    (fun _ => F) (fun _ => he) (fun _ => hF)
  have hφB : ∀ᵐ ω ∂P.toMeasure, (3 : ℝ) ^ (-n) * Classical.normalizedCubeOscillation
      (openCube 0 ((3 : ℝ) ^ n)) (φ ω) ≤
        CO * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((X ω).toNat : ℝ)) * (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ)) := by
    filter_upwards [hφpath, hφ, hfin] with ω hω hφω hfinω
    let k := (X ω).toNat
    have hk : X ω ≤ (k : ℕ∞) := (ENat.natCast_toNat_eq_self.mpr hfinω.ne).ge
    have htests := (fixedCutoffDepth_le_natCast_iff r α δ (fun j => Y j ω) k).mp hk
    have hk₀ := (fixedCutoffDepth_le_natCast_iff r α δ₀ (fun j => Y j ω) k).mpr
      (fun j hj => (htests j hj).trans (mul_le_mul_of_nonneg_right hδ (by positivity)))
    obtain ⟨ψ, hψ, hpath⟩ := hω ()
    rw [fixed_stationary_oscillation_congr hφω hψ]
    exact (hpath 0 k hk₀).2 n hn
  have hφmoment := fixed_stationary_oscillation_moment hCO.le r n X hφm hφB
    (Hmoment P.toMeasure X hX htail)
  obtain ⟨hwmeas, hwB⟩ := Hdir hκ ν s e he n w hw'
  have hη₀ : ∀ᵐ ω ∂P.toMeasure, 0 ≤ Y n ω := ae_of_all _ fun ω =>
    Defect.finiteCutoff_defect_nonneg (originCube d n)
      (Defect.finiteRangeCoeffFamily hκ ν (ShellField.translateSequence 0 ω)) (by norm_num) s.1
  let t := (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ))
  have ht : 0 ≤ t := by positivity
  have ht' : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (by exact_mod_cast sub_nonneg.mpr hn))
  have hw₀ : ∀ᵐ ω ∂P.toMeasure, 0 ≤ (3 : ℝ) ^ (-n) *
      normalizedL2On (openCube 0 ((3 : ℝ) ^ n)) (w ω) :=
    ae_of_all _ fun _ => mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have H := fixed_corrector_moment_add P.toMeasure hp ht ht' hCD.le
    (mul_nonneg hCO.le hK.le) hA hB hwmeas (hY n).aestronglyMeasurable hη₀ hw₀ hwB
    hφmoment (hY₁ n hn) (hY₂ n hn)
  have heq (ω : ShellSequence d) : fixedCutoffCorrectorSize n (φ ω) (w ω) =
      (3 : ℝ) ^ (-n) * Classical.normalizedCubeOscillation (openCube 0 ((3 : ℝ) ^ n)) (φ ω) +
        (3 : ℝ) ^ (-n) * normalizedL2On (openCube 0 ((3 : ℝ) ^ n)) (w ω) := by
    unfold fixedCutoffCorrectorSize
    rw [mul_add]
  simpa only [heq] using H

end SpontaneousStochasticity.Deductions.Slopes
