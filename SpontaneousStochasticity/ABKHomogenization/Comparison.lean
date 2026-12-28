module

public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.Section4.Support.Dirichlet
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import SpontaneousStochasticity.ABKHomogenization.CanonicalCutoff
import SpontaneousStochasticity.ABKHomogenization.Forcing
import SpontaneousStochasticity.ABKHomogenization.Gauge
import SpontaneousStochasticity.CoarseObservables.Model
import SpontaneousStochasticity.Gridholder.ABK
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Algsuperdiff.Section4.Provider.Introduction.GeneratorRenormalizationLimit
import Algsuperdiff.Section4.Provider.Holder.OscillationFamily
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderData

/-! # The zero-trace comparison on the original shell space

The finite-cutoff estimates pass to the ABK full stream with their canonical
scalar. The error is then read on the original shell space, where the regularity
event identifies the ABK and anchored weak equations.
-/

public section

namespace SpontaneousStochasticity.ABKHomogenization

open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Introduction
open Algsuperdiff.Section5.Field Algsuperdiff.Section5.Support
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem comparison_zeroTrace {U : Set (Vec d)} (u : H10Function U) :
    HasZeroTraceDifferenceOn U u.toH1Function 0 := by
  refine ⟨u, ?_, ?_⟩ <;> intro x <;> simp

private theorem comparison_scale_sup {U : Set (Vec d)} {f : Vec d → ℝ} {a B : ℝ}
    (ha : 0 < a) (hf : AEStronglyMeasurable f (volume.restrict U))
    (h : ∀ᵐ x ∂volume.restrict U, a * |f x| ≤ B) :
    ENNReal.ofReal a * eLpNorm f ⊤ (volume.restrict U) ≤ ENNReal.ofReal B := by
  have hb : ∀ᵐ x ∂volume.restrict U, ‖f x‖ ≤ B / a := by
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, le_div_iff₀' ha]
    exact hx
  have hlp : eLpNorm f ⊤ (volume.restrict U) ≤ ENNReal.ofReal (B / a) := by
    simpa using eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞)) hf hb
  calc
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal (B / a) := mul_le_mul_right hlp _
    _ = _ := by
      rw [← ENNReal.ofReal_mul ha.le]
      congr 1
      field_simp

private theorem comparison_moment_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : α → ℝ} (hE : Measurable E) {F B p : ℝ} (hF : 0 ≤ F) (hp : 0 < p)
    (h : (∫⁻ ω, ENNReal.ofReal (E ω) ^ p ∂μ) ≤ ENNReal.ofReal B ^ p) :
    (∫⁻ ω, ENNReal.ofReal (F * E ω) ^ p ∂μ) ^ p⁻¹ ≤ ENNReal.ofReal (F * B) := by
  have hm : Measurable (fun ω => ENNReal.ofReal (E ω) ^ p) :=
    (ENNReal.measurable_ofReal.comp hE).pow_const p
  simp_rw [ENNReal.ofReal_mul hF, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul _ hm]
  apply (ENNReal.rpow_le_rpow (mul_le_mul_right h _) (inv_nonneg.mpr hp.le)).trans
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_rpow_inv hp.ne']

private theorem comparison_fullSample_map (M : ABKModel d) :
    Measure.map (fun ω : FullSample d M.gamma => ω.1.1) (fullSampleLaw M).toMeasure =
      M.P.toMeasure := by
  rw [show (fun ω : FullSample d M.gamma => ω.1.1) =
    (Subtype.val : CutoffSample d → _) ∘ (Subtype.val : FullSample d M.gamma → _) from rfl,
    ← Measure.map_map measurable_subtype_coe measurable_subtype_coe,
    map_fullSampleLaw_val, map_cutoffSampleLaw_val]

private theorem comparison_fullSample_embedding (M : ABKModel d) :
    MeasurableEmbedding (fun ω : FullSample d M.gamma => ω.1.1) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_lowerTailGoodSet d)).comp
    (MeasurableEmbedding.subtype_coe (measurableSet_fullTailGood d M.gamma))

private theorem comparison_originCube_eq_openCube (m : ℤ) :
    openCubeSet (originCube d m) = openCube (0 : Vec d) ((3 : ℝ) ^ m) :=
  (cubeSetAt_zero_eq_openCubeSet m).symm.trans
    (SpontaneousStochasticity.Gridholder.gridholder_cubeSetAt_eq_openCube 0 m)

/-- Theorem B on the anchored coefficient at fixed scale and viscosity,
with a measurable error on the shell space and one event for all loads. -/
theorem anchored_homogenization_comparison (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32), gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          ∀ (m : ℤ) (nu : {v : ℝ // 0 < v}),
            let U := openCube (0 : Vec d) ((3 : ℝ) ^ m)
            let sigma := (effectiveDiffusivity P hP m nu : ℝ)
            ∃ E : ShellSequence d → ℝ, (∀ j, 0 ≤ E j) ∧ Measurable E ∧
              (∀ p : ℝ, 1 ≤ p → p ≤ C⁻¹ * gamma⁻¹ * |Real.log gamma|⁻¹ →
                (∫⁻ j, ENNReal.ofReal (E j) ^ p ∂P.toMeasure) ^ p⁻¹ ≤
                  ENNReal.ofReal (C * (Real.sqrt p + Real.sqrt |Real.log gamma|) *
                    Real.sqrt gamma * |Real.log gamma| ^ 3)) ∧
              ∀ᵐ j ∂P.toMeasure, ∃ hreg : j ∈ OmegaReg d gamma,
                ∀ (g : Vec d → Vec d) (K : ℝ), 0 ≤ K →
                  (∀ x ∈ U, ∀ y ∈ U, vecNorm (g x - g y) ≤ K * Real.sqrt (vecNorm (x - y))) →
                  ∀ (u v : H10Function U),
                    IsDivFormWeakSolutionOn
                      (fun x => nu.1 • (1 : Mat d) + anchoredStream hg ⟨j, hreg⟩ x)
                      U u.toH1Function g →
                    IsDivFormWeakSolutionOn (fun _ => sigma • (1 : Mat d)) U v.toH1Function g →
                    ENNReal.ofReal ((3 : ℝ) ^ (-(m : ℝ))) *
                        eLpNorm (fun x => u.toH1Function.toFun x - v.toH1Function.toFun x)
                          ⊤ (volume.restrict U) ≤
                      ENNReal.ofReal (E j * sigma⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * K) := by
  obtain ⟨g0, C, hg0, hC, hcut⟩ := abk_canonicalCutoff_comparison d cstar hcstar
  let F := max 1 (Real.sqrt (Real.sqrt d))
  have hF : 1 ≤ F := le_max_left _ _
  have hFC : 0 < F * C := mul_pos (zero_lt_one.trans_le hF) hC
  refine ⟨min (1 / 32) g0, F * C, lt_min (by norm_num) hg0, min_le_left _ _, hFC, ?_⟩
  intro gamma hg hgam P hP m nu
  let M := cutoffABKModel P hP nu
  obtain ⟨B, hB0, hBm, hBmom, hBae⟩ := hcut M (cutoffABKModel_cstar P hP nu)
    (hgam.trans (min_le_right _ _)) m
  let val : FullSample d M.gamma → ShellSequence d := fun ω => ω.1.1
  let E := Function.extend val (fun ω => F * B ω.1) (fun _ => 0)
  have he : MeasurableEmbedding val := comparison_fullSample_embedding M
  have hmap : Measure.map val (fullSampleLaw M).toMeasure = P.toMeasure :=
    comparison_fullSample_map M
  have hEval (ω : FullSample d M.gamma) : E (val ω) = F * B ω.1 :=
    he.injective.extend_apply _ _ _
  have hE0 (j : ShellSequence d) : 0 ≤ E j := by
    by_cases hj : ∃ ω, val ω = j
    · obtain ⟨ω, rfl⟩ := hj
      rw [hEval]
      exact mul_nonneg (zero_le_one.trans hF) (hB0 _)
    · have h := Function.extend_apply' (fun ω : FullSample d M.gamma => F * B ω.1)
        (fun _ => (0 : ℝ)) j hj
      exact le_of_eq h.symm
  have hEm : Measurable E := he.measurable_extend
    (measurable_const.mul (hBm.comp measurable_subtype_coe)) measurable_const
  refine ⟨E, hE0, hEm, ?_, ?_⟩
  · intro p hp hpr
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hpr' : p ≤ C⁻¹ * M.gamma⁻¹ * |Real.log M.gamma|⁻¹ := by
      have h := le_mul_of_one_le_left hC.le hF
      exact hpr.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (inv_anti₀ hC h) (inv_nonneg.mpr hg.1.le))
        (inv_nonneg.mpr (abs_nonneg _)))
    rw [← hmap, he.lintegral_map (fun j => ENNReal.ofReal (E j) ^ p)]
    simp_rw [hEval]
    have hm : (∫⁻ ω : FullSample d M.gamma, ENNReal.ofReal (B ω.1) ^ p
        ∂(fullSampleLaw M).toMeasure) ≤
          ENNReal.ofReal (C * (Real.sqrt p + Real.sqrt |Real.log M.gamma|) *
            Real.sqrt M.gamma * |Real.log M.gamma| ^ 3) ^ p := by
      have hval : MeasurableEmbedding (Subtype.val : FullSample d M.gamma → CutoffSample d) :=
        MeasurableEmbedding.subtype_coe (measurableSet_fullTailGood d M.gamma)
      rw [← hval.lintegral_map (fun ω => ENNReal.ofReal (B ω) ^ p), map_fullSampleLaw_val]
      exact hBmom p hp hpr'
    have hBm' : Measurable (fun ω : FullSample d M.gamma => B ω.1) :=
      hBm.comp measurable_subtype_coe
    have h := comparison_moment_const (μ := (fullSampleLaw M).toMeasure) hBm'
      (zero_le_one.trans hF) hp0 hm
    change _ ≤ ENNReal.ofReal (F * C * (Real.sqrt p + Real.sqrt |Real.log M.gamma|) *
      Real.sqrt M.gamma * |Real.log M.gamma| ^ 3)
    simpa only [mul_assoc] using h
  · have hreg : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d gamma := by
      exact (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).2
        (Model.omegaReg_measure_eq_one P hP)
    have hreg' : ∀ᵐ ω ∂(fullSampleLaw M).toMeasure, val ω ∈ OmegaReg d gamma :=
      he.ae_map_iff.mp (by rw [hmap]; exact hreg)
    have hBae' := ae_of_ae_map (μ := (fullSampleLaw M).toMeasure)
      (measurable_subtype_coe.aemeasurable)
      (by rw [map_fullSampleLaw_val]; exact hBae)
    rw [← hmap]
    apply he.ae_map_iff.mpr
    filter_upwards [hreg', hBae'] with ω hω hcutω
    refine ⟨hω, ?_⟩
    rw [← comparison_originCube_eq_openCube m, effectiveDiffusivity_eq_sigmaBar P hP m nu]
    intro g K hK hgK u v hu hv
    let U := openCubeSet (originCube d m)
    have hgK' := abk_halfHolderBound_of_euclidean hK hgK
    have hgK'' : HolderSeminormBoundOn U (1 / 2) (F * K) g :=
      hgK'.mono_const (mul_le_mul_of_nonneg_right (le_max_right _ _) hK)
    have hgL2 : MemVectorL2 U g :=
      Algsuperdiff.Section4.Provider.Schauder.memVectorL2_of_holderSeminormBoundOn (mul_nonneg (zero_le_one.trans hF) hK)
        (by norm_num) hgK''
    have hw := (anchoredStream_weakSolution_iff_abk hg ω hω nu.1 u.toH1Function g).mp hu
    have hsol := clauses_stream_of_cutoff M ω m U (cubeSetAt_zero_eq_openCubeSet m)
      (v := v.toH1Function) (h := 0) hgL2
      (fun L hL uL hztL hwL => hcutω L hL uL v.toH1Function 0 g (F * K) 0 0
        ⟨hztL, hwL⟩ ⟨comparison_zeroTrace v, hv⟩ hgK''
        (Algsuperdiff.Section4.Provider.Holder.holderSeminormBoundOn_zeroH1_grad _)
        (by intro x hx; simp)
        Algsuperdiff.Section4.Provider.Holder.hasGradientOn_zeroH1)
      (comparison_zeroTrace u) hw
    refine comparison_scale_sup (Real.rpow_pos_of_pos (by norm_num) _)
      (u.toH1Function.memL2.aestronglyMeasurable.sub v.toH1Function.memL2.aestronglyMeasurable) ?_
    filter_upwards [hsol.1] with x hx
    rw [hEval]
    simp only [mul_zero, add_zero, Real.rpow_eq_pow] at hx
    refine hx.trans_eq ?_
    ring

end

end SpontaneousStochasticity.ABKHomogenization
