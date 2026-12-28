module

public import SpontaneousStochasticity.Composite.BlockMaxMoments
public import SpontaneousStochasticity.Composite.BlockWholeCube
public import SpontaneousStochasticity.Tiling.Transpose
import SpontaneousStochasticity.Composite.MomentPower
import SpontaneousStochasticity.Composite.BlockMomentOrders
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Algsuperdiff.Section3.Provider.BadEvents.LiteralMeasurabilityEngine
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The neutral block ellipticity moments -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.BadEvents
open Homogenization Homogenization.Book Homogenization.Book.Ch02 MeasureTheory
open SpontaneousStochasticity.Blocks SpontaneousStochasticity.CoarseObservables SpontaneousStochasticity.Grad
open scoped ENNReal

/-- Relative ellipticity of the actual neutral coefficient is measurable
on the entire canonical shell space. -/
theorem composite_neutralBlock_ellipticity_measurable {d : ℕ} [NeZero d]
    (ν : {v : ℝ // 0 < v}) (m h h₀ : ℤ) (Q : TriadicCube d)
    (S : {r : ℝ // 0 < r}) {s : ℝ} (hs : 0 < s) :
    Measurable fun j => relativeCoarseEllipticity Q (composite_neutralBlockFamily ν m h h₀ j) s S := by
  let k := retainedShellSum (d := d) (m + h) (Finset.Ioc m (m + h₀)) ∅
  let a := fun j => skewRegCoeff ν.1 (k j)
  have hk : Measurable k := (measurable_retainedShellSum _ _ _).mono
    (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have ha : Measurable a := (measurable_skewRegCoeff ν.1).comp hk
  have hC (j : ShellSequence d) : Ch04.AELocallyUniformlyEllipticField (a j) :=
    skewRegCoeff_locallyUniformlyElliptic ν.1 ν.2 (k j) (retainedShellSum_skew _ _ _ j)
  have hL := measurable_comp_lambdaSqCoeffField_inv ha hC Q hs (.finite 1) (by norm_num)
  have hU := measurable_comp_LambdaSqCoeffField ha hC Q hs (.finite 1) (by norm_num)
  have he (j : ShellSequence d) : relativeCoarseEllipticity Q (composite_neutralBlockFamily ν m h h₀ j) s S =
      S.1⁻¹ * Ch04.LambdaSqCoeffField Q s (.finite 1) (a j) +
      S.1 * (Ch04.lambdaSqCoeffField Q s (.finite 1) (a j))⁻¹ := by
    unfold relativeCoarseEllipticity Ch04.LambdaSqCoeffField Ch04.lambdaSqCoeffField
    simp only [dite_eq_left (hC j)]
    rfl
  simp_rw [he]
  exact (measurable_const.mul hU).add (measurable_const.mul hL)

private theorem relative_ellipticity_nonneg {d : ℕ} [NeZero d] (Q : TriadicCube d) (a : TriadicCoeffFamily d)
    (S : {r : ℝ // 0 < r}) {s : ℝ} (hs : 0 < s) :
    0 ≤ relativeCoarseEllipticity Q a s S := by
  exact add_nonneg (mul_nonneg (inv_nonneg.mpr S.2.le) (LambdaSq_nonneg Q a hs (by norm_num)))
    (mul_nonneg S.2.le (inv_nonneg.mpr (lambdaSq_nonneg Q a hs (by norm_num))))

private theorem relative_ellipticity_antitone {d : ℕ} [NeZero d] (Q : TriadicCube d) (a : TriadicCoeffFamily d)
    (S : {r : ℝ // 0 < r}) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    relativeCoarseEllipticity Q a t S ≤ relativeCoarseEllipticity Q a s S := by
  unfold relativeCoarseEllipticity
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (LambdaSq_antitone Q a hs hst (by norm_num)) (inv_nonneg.mpr S.2.le)
  · exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (lambdaSq_pos Q a hs (by norm_num)) (lambdaSq_mono Q a hs hst (by norm_num))) S.2.le

private theorem block_ellipticity_moments_of_height {d : ℕ} (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d))
        (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) (m : ℤ)
        (c₁ : ℝ), 0 < c₁ → c₁ ≤ 1 → ∀ (h : ℕ), 4 ≤ h →
        (h : ℤ) = ⌊c₁ / Real.sqrt γ⌋ → ∀ (h₀ : ℤ), 1 ≤ h₀ → 4 * h₀ ≤ (h : ℤ) →
        ∀ (z : Vec d) (adjoint : Bool) (p : ℝ), 1 ≤ p →
          let S := effectiveDiffusivity P hP m ν
          let Q := originCube d (m + (h : ℤ))
          let a := fun j => if adjoint then Tiling.tilingTransposeFamily (composite_neutralBlockFamily ν m h h₀ j)
            else composite_neutralBlockFamily ν m h h₀ j
          let μ := P.toMeasure
          let Z := fun j => relativeCoarseEllipticity Q (a (ShellField.translateSequence z j)) (1 / 64) S
          let Y := fun j => relativeCoarseEllipticity Q (a j) (1 / 32) S ^ 128
          eLpNorm Z (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * p ^ 4) ∧
            Integrable Y μ ∧ (∫ j, Y j ∂μ) ≤ C := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g, A, hg, hg₃₂, hA, hmax⟩ := composite_block_max_majorant_moment hd cstar hcstar
  obtain ⟨B, hB, hpoint⟩ := composite_block_ellipticity_majorant hd
  let C := B * (1 + A)
  have hC : 0 < C := by dsimp only [C]; positivity
  let K := max C ((C * (128 : ℝ) ^ 4) ^ 128)
  refine ⟨g, K, hg, hg₃₂, hC.trans_le (le_max_left _ _), ?_⟩
  intro γ hγ hsmall P hP ν m c₁ _ hc₁ h hh hhfloor h₀ hh₀ hh₀₄ z adjoint p hp S Q a μ Z Y
  let M := cutoffABKModel P hP ν
  let μc := (Cutoff.cutoffSampleLaw M).toMeasure
  let T : Cutoff.CutoffSample d → ShellSequence d := Subtype.val
  have hT : MeasurePreserving T μc μ := ⟨measurable_subtype_coe, Cutoff.map_cutoffSampleLaw_val M⟩
  let F := fun j : ShellSequence d => composite_neutralBlockFamily ν m h h₀ j
  have hs : ∀ j s, relativeCoarseEllipticity Q (a j) s S = relativeCoarseEllipticity Q (F j) s S := by
    intro j s
    cases adjoint
    · rfl
    · exact Tiling.tiling_Z_transpose Q (F j) s S
  let Z₀ := fun j => relativeCoarseEllipticity Q (F j) (1 / 64) S
  let Y₀ := fun j => relativeCoarseEllipticity Q (F j) (1 / 32) S
  have hZm : Measurable Z₀ := composite_neutralBlock_ellipticity_measurable ν m h h₀ Q S (by norm_num)
  have hYm : Measurable Y₀ := composite_neutralBlock_ellipticity_measurable ν m h h₀ Q S (by norm_num)
  have hZ₀ (j) : 0 ≤ Z₀ j := relative_ellipticity_nonneg Q (F j) S (by norm_num)
  have hY₀ (j) : 0 ≤ Y₀ j := relative_ellipticity_nonneg Q (F j) S (by norm_num)
  have hshift : MeasurePreserving (ShellField.translateSequence z) μ μ := by
    exact ⟨ShellField.measurable_translateSequence z, (Cutoff.sequenceLaw_stationary M z)⟩
  have hH : (h : ℝ) * Real.sqrt γ ≤ 1 := by
    have hh' : (h : ℝ) ≤ c₁ / Real.sqrt γ := by
      exact_mod_cast hhfloor.symm ▸ Int.floor_le (c₁ / Real.sqrt γ)
    exact (composite_block_height_bounds hγ ((hsmall.trans hg₃₂).trans (by norm_num)) hc₁ h hh').2.2
  have hm : Q.scale - (h : ℤ) = m := by simp [Q, originCube]
  let R := fun ω : Cutoff.CutoffSample d =>
    let a₀ := Cutoff.coefficientCutoffTriadicCoeffFamily M m ω
    let B₀ := ShellField.scale S.1⁻¹ (Provider.Stream.shellIncrement ω.1 (m + h₀) (m + (h : ℤ)))
    finsetSupReal (descendantsAtScale Q m) (fun W => blockDefectMajorant
      (blockDerivativeSize W.scale (cubeBasePoint W) B₀)
      (S.1 * (lambdaSq W (1 / 512) (.finite 2) a₀)⁻¹)
      (S.1⁻¹ * LambdaSq W (1 / 512) (.finite 2) a₀) (skewSupNorm (openCubeSet W) B₀))
  have hR (u : ℝ) (hu : 1 ≤ u) : eLpNorm R (ENNReal.ofReal u) μc ≤ ENNReal.ofReal (A * u ^ 4) := by
    have he := hmax γ hγ hsmall P hP ν Q h (by omega) hH h₀ (by omega) (by omega) u hu
    simp only [hm] at he
    exact he
  have hreg := (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).mpr
    (Model.omegaReg_measure_eq_one P hP)
  have hpt : ∀ᵐ ω ∂μc, Z₀ ω.1 ≤ B * (1 + R ω) := by
    filter_upwards [hT.quasiMeasurePreserving.ae hreg] with ω hw
    let j : OmegaReg d γ := ⟨ω.1, hw⟩
    have he : Gauge.cutoffSampleOfOmegaReg hγ j = ω := Subtype.ext rfl
    have hh' := hpoint M hγ Q h h₀ (by omega) (by omega) j
    simp only [hm, he] at hh'
    exact hh'
  have hnorm (u : ℝ) (hu : 1 ≤ u) : eLpNorm Z₀ (ENNReal.ofReal u) μ ≤ ENNReal.ofReal (C * u ^ 4) := by
    rw [← eLpNorm_comp_measurePreserving hZm.aestronglyMeasurable hT]
    calc
      _ ≤ eLpNorm (B • ((fun _ => (1 : ℝ)) + R)) (ENNReal.ofReal u) μc := by
        apply eLpNorm_mono_ae_real (hZm.comp hT.measurable).aestronglyMeasurable
        filter_upwards [hpt] with ω hw
        change ‖Z₀ ω.1‖ ≤ B * (1 + R ω)
        rwa [Real.norm_eq_abs, abs_of_nonneg (hZ₀ ω.1)]
      _ ≤ _ := by
        have h₁ : 1 ≤ ENNReal.ofReal u := by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hu
        have hsum : eLpNorm ((fun _ => (1 : ℝ)) + R) (ENNReal.ofReal u) μc ≤
            ENNReal.ofReal (1 + A * u ^ 4) := by
          refine (eLpNorm_add_le h₁).trans ?_
          rw [eLpNorm_const 1 (zero_lt_one.trans_le h₁).ne' (IsProbabilityMeasure.ne_zero μc),
            measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_eq_abs, abs_one,
            ENNReal.ofReal_add (by norm_num) (by positivity)]
          exact add_le_add_right (hR u hu) _
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hB.le]
        refine (mul_le_mul_right hsum _).trans ?_
        rw [← ENNReal.ofReal_mul hB.le]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [C]
        have hpow : 1 ≤ u ^ 4 := one_le_pow₀ hu
        nlinarith only [mul_le_mul_of_nonneg_left hpow hB.le]
  have hYnorm : eLpNorm Y₀ 128 μ ≤ ENNReal.ofReal (C * (128 : ℝ) ^ 4) := by
    have he := hnorm 128 (by norm_num)
    rw [show ENNReal.ofReal 128 = 128 by norm_num] at he
    refine (eLpNorm_mono_ae_real hYm.aestronglyMeasurable (g := Z₀) ?_).trans he
    exact Filter.Eventually.of_forall fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hY₀ j)]
      exact relative_ellipticity_antitone Q (F j) S (by norm_num) (by norm_num)
  have heZ : Z = Z₀ ∘ ShellField.translateSequence z := funext fun j => hs _ _
  have heY : Y = fun j => Y₀ j ^ 128 := funext fun j => congrArg (· ^ (128 : ℕ)) (hs j _)
  rw [heZ, heY, eLpNorm_comp_measurePreserving hZm.aestronglyMeasurable hshift]
  obtain ⟨hi, hb⟩ := composite_moment_power_integral (μ := μ) hY₀
    (A := C * (128 : ℝ) ^ 4) (by positivity) (n := 128) (by norm_num) (by simpa using hYnorm)
  exact ⟨(hnorm p hp).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))),
    hi, hb.trans (le_max_right _ _)⟩

/-- The neutral coefficient and its adjoint satisfy both ellipticity
moment bounds. An arbitrary real translate of the block is represented
by translating the sequence before reading its compatible triadic family. -/
theorem composite_block_ellipticity_moments {d : ℕ} (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d))
        (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) (m : ℤ)
        (c₁ : ℝ), 0 < c₁ → c₁ ≤ 1 →
        let h := blockWidth c₁ γ
        4 ≤ h → ∀ (h₀ : ℤ), 1 ≤ h₀ → 4 * h₀ ≤ h →
        ∀ (z : Vec d) (adjoint : Bool) (p : ℝ), 1 ≤ p →
          let S := effectiveDiffusivity P hP m ν
          let Q := originCube d (m + h)
          let a := fun j => if adjoint then Tiling.tilingTransposeFamily (composite_neutralBlockFamily ν m h h₀ j)
            else composite_neutralBlockFamily ν m h h₀ j
          let μ := P.toMeasure
          let Z := fun j => relativeCoarseEllipticity Q (a (ShellField.translateSequence z j)) (1 / 64) S
          let Y := fun j => relativeCoarseEllipticity Q (a j) (1 / 32) S ^ 128
          eLpNorm Z (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * p ^ 4) ∧
            Integrable Y μ ∧ (∫ j, Y j ∂μ) ≤ C := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g, C, hg, hg₃₂, hC, hbound⟩ := block_ellipticity_moments_of_height hd cstar hcstar
  refine ⟨g, C, hg, hg₃₂, hC, ?_⟩
  intro γ hγ hsmall P hP ν m c₁ hc₁₀ hc₁ h hh h₀ hh₀ hh₀₄ z adjoint p hp
  have he : (h.toNat : ℤ) = h := Int.toNat_of_nonneg (by omega)
  have he' : (h.toNat : ℤ) = ⌊c₁ / Real.sqrt γ⌋ := by
    rw [he, div_eq_mul_inv]
    rfl
  have hb := hbound γ hγ hsmall P hP ν m c₁ hc₁₀ hc₁ h.toNat (by omega) he'
    h₀ hh₀ (by omega) z adjoint p hp
  simpa only [he] using hb

end SpontaneousStochasticity.Composite
