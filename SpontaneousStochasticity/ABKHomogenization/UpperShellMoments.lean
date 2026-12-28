module

public import SpontaneousStochasticity.ABKHomogenization.UpperShellSize
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
import SpontaneousStochasticity.ABKHomogenization.Size
import SpontaneousStochasticity.CoarseObservables.Model
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Algsuperdiff.Section3.Provider.Stream.TranslatedTransport
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Moments of the normalized upper-shell size

Use the translated Gaussian shell bounds at scale `n + 1`. Every shell
above `n` is at least this large. Minkowski's inequality sums the resulting
geometric series before division by the canonical effective diffusivity.
-/

public section

namespace SpontaneousStochasticity.ABKHomogenization

open Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.Stream
open Homogenization Homogenization.IndependentSums MeasureTheory
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private def upperShellRatio : ℝ := (3 : ℝ) ^ (-1 / 2 : ℝ)

private theorem upperShellRatio_nonneg : 0 ≤ upperShellRatio :=
  Real.rpow_nonneg (by norm_num) _

private theorem upperShellRatio_lt_one : upperShellRatio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

private theorem upperShell_weight_le (gamma : ℝ) (hg : gamma ≤ 1 / 32) (n : ℤ) (r : ℕ) :
    (3 : ℝ) ^ n * (3 : ℝ) ^ ((gamma - 1) * ((n + 1 + (r : ℤ) : ℤ) : ℝ)) ≤
      (3 : ℝ) ^ (gamma * (n : ℝ)) * upperShellRatio ^ r := by
  dsimp only [upperShellRatio]
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_intCast,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have h := mul_nonneg (show 0 ≤ (1 : ℝ) / 2 - gamma by linarith only [hg]) hr
  nlinarith only [h, hg]

private def weightedUpperShell (n : ℤ) (z : Vec d) (r : ℕ) (j : ShellSequence d) : ℝ :=
  (3 : ℝ) ^ n * upperShellGauge n z r j

private theorem weightedUpperShell_nonneg (n : ℤ) (z : Vec d) (r : ℕ) (j : ShellSequence d) :
    0 ≤ weightedUpperShell n z r j := mul_nonneg (by positivity) (upperShellGauge_nonneg n z r j)

private theorem weightedUpperShell_measurable (n : ℤ) (z : Vec d) (r : ℕ) :
    Measurable (weightedUpperShell n z r) :=
  measurable_const.mul (upperShellGauge_measurable n z r)

private theorem weightedUpperShell_eLpNorm' (M : ABKModel d) (hgam : M.gamma ≤ 1 / 32)
    (n : ℤ) (z : Vec d) (r : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm' (weightedUpperShell n z r) p M.P.toMeasure ≤
      ENNReal.ofReal (gammaMomentConst 2 * Real.sqrt p *
        (3 : ℝ) ^ (M.gamma * (n : ℝ)) * upperShellRatio ^ r) := by
  let k := n + 1 + (r : ℤ)
  let A := (3 : ℝ) ^ n * (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ))
  have hA : 0 < A := by dsimp [A]; positivity
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have htail : IsBigOWith M.P.toMeasure (gammaSigma 2) (weightedUpperShell n z r) A :=
    IsBigOWith.const_mul (by positivity : 0 ≤ (3 : ℝ) ^ n)
      (isBigOWith_gammaSigma_shellDerivGauge_cube_translate M
        (ell := n + 1) (k := k) (by dsimp only [k]; omega) z)
  have hm := lintegral_rpow_le_of_isBigOWith_gammaSigma (by norm_num : (0 : ℝ) < 2)
    hA hp (weightedUpperShell_nonneg n z r) (weightedUpperShell_measurable n z r).aemeasurable htail
  have hG : 0 < gammaMomentConst 2 := gammaMomentConst_pos (by norm_num)
  have hcap : 0 ≤ gammaMomentConst 2 * p ^ (2 : ℝ)⁻¹ * A := by positivity
  have hb : eLpNorm' (weightedUpperShell n z r) p M.P.toMeasure ≤
      ENNReal.ofReal (gammaMomentConst 2 * Real.sqrt p * A) := by
    have hz : p ^ (2 : ℝ)⁻¹ = Real.sqrt p := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    have he (j : ShellSequence d) :
        ‖weightedUpperShell n z r j‖ₑ ^ p = ENNReal.ofReal (weightedUpperShell n z r j ^ p) := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (weightedUpperShell_nonneg n z r j),
        ENNReal.ofReal_rpow_of_nonneg (weightedUpperShell_nonneg n z r j) hp0.le]
    rw [eLpNorm'_eq_lintegral_enorm, one_div, ← hz]
    simp_rw [he]
    rw [← ENNReal.rpow_rpow_inv hp0.ne' (ENNReal.ofReal _)]
    apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hp0.le)
    rw [ENNReal.ofReal_rpow_of_nonneg hcap hp0.le]
    exact hm
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc (gammaMomentConst 2 * Real.sqrt p)]
  exact mul_le_mul_of_nonneg_left (upperShell_weight_le M.gamma hgam n r)
    (mul_nonneg hG.le (Real.sqrt_nonneg p))

private theorem upperShell_partial_moment (M : ABKModel d) (hgam : M.gamma ≤ 1 / 32)
    (n : ℤ) (z : Vec d) (N : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ j : ShellSequence d, (ENNReal.ofReal (∑ r ∈ Finset.range N,
      weightedUpperShell n z r j)) ^ p ∂M.P.toMeasure) ≤
      ENNReal.ofReal (gammaMomentConst 2 * (1 - upperShellRatio)⁻¹ * Real.sqrt p *
        (3 : ℝ) ^ (M.gamma * (n : ℝ))) ^ p := by
  let A := gammaMomentConst 2 * Real.sqrt p * (3 : ℝ) ^ (M.gamma * (n : ℝ))
  have hA : 0 ≤ A := by
    dsimp only [A]
    have := gammaMomentConst_pos (by norm_num : (0 : ℝ) < 2)
    positivity
  have hp0 := zero_lt_one.trans_le hp
  have hgeom : ∑ r ∈ Finset.range N, upperShellRatio ^ r ≤ (1 - upperShellRatio)⁻¹ := by
    rw [← tsum_geometric_of_lt_one upperShellRatio_nonneg upperShellRatio_lt_one]
    exact (summable_geometric_of_lt_one upperShellRatio_nonneg upperShellRatio_lt_one).sum_le_tsum
      _ (fun r _ => pow_nonneg upperShellRatio_nonneg _)
  have hfs := eLpNorm'_sum_le (μ := M.P.toMeasure)
    (s := Finset.range N) (f := weightedUpperShell n z)
    (fun r _ => (weightedUpperShell_measurable n z r).aestronglyMeasurable) hp
  have hs : (∑ r ∈ Finset.range N, eLpNorm' (weightedUpperShell n z r) p M.P.toMeasure) ≤
      ENNReal.ofReal (A * (1 - upperShellRatio)⁻¹) := by
    calc
      _ ≤ ∑ r ∈ Finset.range N, ENNReal.ofReal (A * upperShellRatio ^ r) :=
        Finset.sum_le_sum fun r _ => weightedUpperShell_eLpNorm' M hgam n z r hp
      _ = ENNReal.ofReal (A * ∑ r ∈ Finset.range N, upperShellRatio ^ r) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
          (fun r _ => mul_nonneg hA (pow_nonneg upperShellRatio_nonneg _))]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgeom hA)
  have hroot := (eLpNorm'_eq_lintegral_enorm _ _ _).symm.trans_le (hfs.trans hs)
  have hint := ENNReal.rpow_le_rpow hroot hp0.le
  rw [one_div, ENNReal.rpow_inv_rpow hp0.ne'] at hint
  have hsum (j : ShellSequence d) :
      0 ≤ ∑ r ∈ Finset.range N, weightedUpperShell n z r j :=
    Finset.sum_nonneg fun r _ => weightedUpperShell_nonneg n z r j
  simp only [Finset.sum_apply] at hint
  calc
    _ = ∫⁻ j : ShellSequence d, ‖∑ r ∈ Finset.range N, weightedUpperShell n z r j‖ₑ ^ p
        ∂M.P.toMeasure := by
      apply lintegral_congr
      intro j
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hsum j)]
    _ ≤ _ := by
      refine hint.trans_eq ?_
      congr 2
      dsimp only [A]
      ring

private theorem upperShell_raw_moment (M : ABKModel d) (hgam : M.gamma ≤ 1 / 32)
    (hreg : ∀ᵐ j ∂M.P.toMeasure, j ∈ OmegaReg d M.gamma)
    (n : ℤ) (z : Vec d) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ j : OmegaReg d M.gamma, upperShellSize j n z ^ p
        ∂Measure.comap Subtype.val M.P.toMeasure) ^ p⁻¹ ≤
      ENNReal.ofReal (gammaMomentConst 2 * (1 - upperShellRatio)⁻¹ * Real.sqrt p *
        (3 : ℝ) ^ (M.gamma * (n : ℝ))) := by
  let mu : Measure (OmegaReg d M.gamma) := Measure.comap Subtype.val M.P.toMeasure
  let S (N : ℕ) (j : ShellSequence d) := ENNReal.ofReal
    (∑ r ∈ Finset.range N, weightedUpperShell n z r j)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hgm : M.gamma < 1 := hgam.trans_lt (by norm_num)
  have hm : ∀ N, Measurable (fun j => S N j ^ p) := fun N =>
    (ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun r _ =>
      weightedUpperShell_measurable n z r)).pow_const p
  have hS (j : ShellSequence d) : Monotone (fun N => S N j) := by
    intro N N' hNN'
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNN')
      (fun r _ _ => weightedUpperShell_nonneg n z r j))
  have hmap : Measure.map (Subtype.val : OmegaReg d M.gamma → ShellSequence d) mu =
      M.P.toMeasure := by
    rw [map_comap_subtype_coe (Model.omegaReg_measurableSet M.gamma)]
    exact Measure.restrict_eq_self_of_ae_mem hreg
  have he : MeasurableEmbedding (Subtype.val : OmegaReg d M.gamma → ShellSequence d) :=
    MeasurableEmbedding.subtype_coe (Model.omegaReg_measurableSet M.gamma)
  have hb : (∫⁻ j : OmegaReg d M.gamma, upperShellSize j n z ^ p ∂mu) ≤
      ENNReal.ofReal (gammaMomentConst 2 * (1 - upperShellRatio)⁻¹ * Real.sqrt p *
        (3 : ℝ) ^ (M.gamma * (n : ℝ))) ^ p := by
    calc
      _ ≤ ∫⁻ j : OmegaReg d M.gamma, (⨆ N : ℕ, S N j.1) ^ p ∂mu :=
        lintegral_mono fun j => ENNReal.rpow_le_rpow (upperShellSize_le_gaugeSup hgm j n z) hp0.le
      _ = ∫⁻ j : ShellSequence d, (⨆ N : ℕ, S N j) ^ p ∂M.P.toMeasure := by
        rw [← hmap, he.lintegral_map]
      _ = ⨆ N : ℕ, ∫⁻ j : ShellSequence d, S N j ^ p ∂M.P.toMeasure := by
        have h (j : ShellSequence d) : (⨆ N : ℕ, S N j) ^ p = ⨆ N : ℕ, S N j ^ p :=
          (ENNReal.orderIsoRpow p hp0).map_iSup _
        simp_rw [h]
        exact lintegral_iSup hm (fun N N' hh j => ENNReal.rpow_le_rpow (hS j hh) hp0.le)
      _ ≤ _ := iSup_le fun N => upperShell_partial_moment M hgam n z N hp
  exact (ENNReal.rpow_le_rpow hb (inv_nonneg.mpr hp0.le)).trans_eq (ENNReal.rpow_rpow_inv hp0.ne' _)

/-- The upper-shell derivative moment from the paper, with the original
probability law restricted to its conull regularity event. -/
theorem upperShellSize_normalized_moment (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          ∀ (n : ℤ) (z : Vec d) (nu : {v : ℝ // 0 < v}) (p : ℝ), 1 ≤ p →
            (∫⁻ j : OmegaReg d gamma,
              (upperShellSize j n z * ENNReal.ofReal (effectiveDiffusivity P hP n nu : ℝ)⁻¹) ^ p
                ∂Measure.comap Subtype.val P.toMeasure) ^ p⁻¹ ≤
              ENNReal.ofReal (C * Real.sqrt (p * gamma)) := by
  obtain ⟨g0, hg0, hg032, hsize⟩ := effectiveDiffusivity_size d cstar hcstar
  let K := gammaMomentConst 2 * (1 - upperShellRatio)⁻¹
  have hK : 0 < K := mul_pos (gammaMomentConst_pos (by norm_num))
    (inv_pos.mpr (sub_pos.mpr upperShellRatio_lt_one))
  refine ⟨g0, 2 * K / Real.sqrt cstar, hg0, hg032,
    div_pos (mul_pos (by norm_num) hK) (Real.sqrt_pos.2 hcstar), ?_⟩
  intro gamma hgamma hgamma0 P hP n z nu p hp
  let M := cutoffABKModel P hP nu
  let σ := (effectiveDiffusivity P hP n nu : ℝ)
  let μ : Measure (OmegaReg d gamma) := Measure.comap Subtype.val P.toMeasure
  have hs : 0 < σ := (effectiveDiffusivity P hP n nu).2
  have hslo : 1 / 2 * Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (n : ℝ)) ≤ σ :=
    (hsize gamma hgamma hgamma0 P hP n nu).2.2.1
  have hp0 := zero_lt_one.trans_le hp
  have hreg : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d gamma :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).2
      (Model.omegaReg_measure_eq_one P hP)
  have hraw := upperShell_raw_moment M (hgamma0.trans hg032) hreg n z hp
  change (∫⁻ j, upperShellSize j n z ^ p ∂μ) ^ p⁻¹ ≤
    ENNReal.ofReal (K * Real.sqrt p * (3 : ℝ) ^ (gamma * (n : ℝ))) at hraw
  have hfin : (ENNReal.ofReal σ)⁻¹ ^ p ≠ ⊤ := by
    rw [← ENNReal.ofReal_inv_of_pos hs, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hs.le) hp0.le]
    exact ENNReal.ofReal_ne_top
  change (∫⁻ j, (upperShellSize j n z * ENNReal.ofReal σ⁻¹) ^ p ∂μ) ^ p⁻¹ ≤ _
  rw [ENNReal.ofReal_inv_of_pos hs]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  rw [lintegral_mul_const' _ _ hfin,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le), ENNReal.rpow_rpow_inv hp0.ne']
  refine (mul_le_mul_left hraw _).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos hs, ← ENNReal.ofReal_mul' (inv_nonneg.mpr hs.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv, div_le_iff₀ hs, Real.sqrt_mul hp0.le]
  have hcoeff : (2 * K / Real.sqrt cstar * (Real.sqrt p * Real.sqrt gamma)) *
      (1 / 2 * Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (n : ℝ))) =
      K * Real.sqrt p * (3 : ℝ) ^ (gamma * (n : ℝ)) := by
    rw [Real.sqrt_div hcstar.le]
    field_simp [Real.sqrt_ne_zero'.2 hcstar, Real.sqrt_ne_zero'.2 hgamma]
  rw [← hcoeff]
  exact mul_le_mul_of_nonneg_left hslo (by positivity)

end

end SpontaneousStochasticity.ABKHomogenization
