module

public import SpontaneousStochasticity.Composite.BlockMeanTile
public import SpontaneousStochasticity.Composite.RestoredBlockScalar
import SpontaneousStochasticity.Composite.SmallResponse
import SpontaneousStochasticity.Grad.AnnealedIntegrability
import Homogenization.CoarseGraining.Translation
import SpontaneousStochasticity.Tiling.CubeCoordinates

/-! # Mean defect and effective conductivities of the block fields -/

public section

namespace SpontaneousStochasticity.Composite

open Homogenization Homogenization.Book.Ch04 MeasureTheory
open SpontaneousStochasticity.Blocks SpontaneousStochasticity.Grad

private theorem translate_origin_openCube {d : ℕ} (z : Vec d) (n : ℤ) :
    translateSet z (openCubeSet (originCube d n)) = openCube z ((3 : ℝ) ^ n) := by
  have hcenter : triadicCubeShift (originCube d n) = 0 := by
    funext i
    simp [triadicCubeShift, originCube]
  simpa only [Homogenization.Book.Ch02.cubeDomain_coe, hcenter, zero_add, cubeScaleFactor_originCube] using
    Tiling.tiling_translate_cubeDomain (originCube d n) z

private theorem block_response_openCube_integrable {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (z : Vec d) (n : ℤ) (p q : Vec d) :
    let μ := shellSkewCoeffLaw P ν.1 hκ
    let J := fun a : RegCoeffField d => ResponseJ (openCube z ((3 : ℝ) ^ n)) p q a.toFun
    Integrable J μ ∧ (∫ a, J a ∂μ) = expectedResponseJCubeSet μ (originCube d n) p q := by
  intro μ J
  let R := originCube d n
  let F := restrictionResponseJObservableCubeSet R p q
  have hM : MeasurePreserving (translateReg z) μ μ :=
    ⟨measurable_translateReg z, shellSkewCoeffLaw_stationary hP ν.1 hκ z⟩
  have hi : Integrable F μ :=
    (shellSkewCoeffLaw_carrier ν.1 ν.2 hκ).integrable_restrictionResponseJObservableCubeSet_of_integrable_coarseFullBlockMatrixAtCube
      R p q (integrable_shell_coarseBlocks hP hκ ν.1 ν.2 R)
  have he : J = F ∘ translateReg z := by
    funext a
    change ResponseJ (openCube z ((3 : ℝ) ^ n)) p q a.toFun =
      ResponseJ (cubeSet R) p q (translateReg z a).toFun
    rw [← translate_origin_openCube, ResponseJ_translateSet_eq_translateCoeffField,
      responseJ_cubeSet_eq_openCubeSet_of_triadicCube]
    rfl
  rw [he]
  refine ⟨?_, ?_⟩
  · have hh : Integrable F (Measure.map (translateReg z) μ) := hM.map_eq.symm ▸ hi
    exact (integrable_map_measure hh.aestronglyMeasurable hM.measurable.aemeasurable).mp hh
  · change (∫ a, F (translateReg z a) ∂μ) = ∫ a, F a ∂μ
    exact integral_comp_eq_of_map_eq hM.measurable hM.map_eq F hi.aestronglyMeasurable

/-- The neutral block meets the small-response criterion on every cube
above the base scale, after fixing a disorder threshold uniform in the
block width parameter and the direction. -/
theorem composite_block_small_response {d : ℕ} (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧ 2 * C * Real.sqrt γ₀ ≤ 1 / 2 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d))
        (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) (m : ℤ) (c₁ : ℝ),
        0 < c₁ → c₁ ≤ 1 →
        let h := blockWidth c₁ γ
        ∀ (_hh : 4 ≤ h) (h₀ : ℤ) (_hh₀ : 1 ≤ h₀) (_hh₀₄ : 4 * h₀ ≤ h) (e : Vec d),
        vecNormSq e = 1 →
        let hκ := composite_band_isStationarySkewField hP m (m + h₀) (m + h) (by omega) (by omega) false
        let μ := shellSkewCoeffLaw P ν.1 hκ
        let s := (effectiveDiffusivity P hP m ν : ℝ)
        ∀ n : ℤ, m ≤ n →
          shellExpectedResponseAt μ n s e ≤ C * c₁ * Real.sqrt γ ∧
          2 * shellExpectedResponseAt μ n s e ≤ 1 / 2 := by
  obtain ⟨gT, C, hgT, hgT₃₂, hC, htile⟩ := composite_block_mean_tile hd cstar hcstar
  obtain ⟨g, hg, hgT', hgate, hsmall⟩ := block_small_response_threshold C gT hC hgT
  refine ⟨g, C, hg, hgT'.trans hgT₃₂, hC, hgate, ?_⟩
  intro γ hγ hγg P hP ν m c₁ hc₁ hc₁₁ h hh h₀ hh₀ hh₀₄ e he hκ μ s n hn
  have hb : shellExpectedResponseAt μ m s e ≤ C * c₁ * Real.sqrt γ :=
    htile γ hγ (hγg.trans hgT') P hP ν m c₁ hc₁ hc₁₁ hh h₀ hh₀ hh₀₄ e he
  have hmono : Antitone (fun n => shellExpectedResponseAt μ n s e) :=
    shell_expectedResponse_antitone hP hκ ν.1 ν.2 ((Real.sqrt s)⁻¹ • e) (Real.sqrt s • e)
  have he' := (hmono hn).trans hb
  exact ⟨he', hsmall γ c₁ _ hγ hγg hc₁₁ he'⟩

/-- The neutral response on every translated cube above the base scale,
the mean defect and scalar of the neutral field, and the two restored
scalars, with one disorder threshold depending only on d and cstar. -/
theorem composite_block_mean_defect_and_conductivity {d : ℕ} (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d))
        (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) (m : ℤ) (c₁ : ℝ),
        0 < c₁ → c₁ ≤ 1 →
        let h := blockWidth c₁ γ
        ∀ (_hh : 4 ≤ h) (h₀ : ℤ) (_hh₀ : 1 ≤ h₀) (_hh₀₄ : 4 * h₀ ≤ h) (e : Vec d),
        vecNormSq e = 1 →
        let hκ := composite_band_isStationarySkewField hP m (m + h₀) (m + h) (by omega) (by omega) false
        let hPos := retainedShellSum_cutoff_isStationarySkewField hP (m + h)
        let hNeg := composite_band_isStationarySkewField hP m (m + h₀) (m + h) (by omega) (by omega) true
        let μ := shellSkewCoeffLaw P ν.1 hκ
        let s := (effectiveDiffusivity P hP m ν : ℝ)
        let S := (effectiveDiffusivity P hP (m + h) ν : ℝ)
        (∀ (z : Vec d) (n : ℤ), m ≤ n →
          let J := fun a : RegCoeffField d => ResponseJ (openCube z ((3 : ℝ) ^ n))
            ((Real.sqrt s)⁻¹ • e) (Real.sqrt s • e) a.toFun
          Integrable J μ ∧ (∫ a, J a ∂μ) ≤ C * c₁ * Real.sqrt γ) ∧
        s / 2 ≤ shellEffectiveConductivity μ ∧ shellEffectiveConductivity μ ≤ 2 * s ∧
        shellMeanDefect μ (m + h) ≤ C * c₁ * Real.sqrt γ ∧
        shellEffectiveConductivity (shellSkewCoeffLaw P ν.1 hPos) = S ∧
        shellEffectiveConductivity (shellSkewCoeffLaw P ν.1 hNeg) = S ∧
        s / 2 ≤ S ∧ S ≤ 2 * s := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨gT, C, hgT, _, hC, _, hsmall⟩ := composite_block_small_response hd cstar hcstar
  obtain ⟨gR, hgR, hgR', hrestored⟩ := restored_block_scalar_bounds d cstar hcstar
  let g := min gT gR
  have hg : 0 < g := lt_min hgT hgR
  have hg1 : g ≤ gT := min_le_left _ _
  have hg2 : g ≤ gR := min_le_right _ _
  have hg' := (mul_le_mul_of_nonneg_left hg2 (by norm_num : (0 : ℝ) ≤ 8)).trans hgR'
  refine ⟨g, 2 * C, hg, hg', by positivity, ?_⟩
  intro γ hγ hγg P hP ν m c₁ hc₁ hc₁₁ h hh h₀ hh₀ hh₀₄ e he hκ hPos hNeg μ s S
  let p := (Real.sqrt s)⁻¹ • e
  let q := Real.sqrt s • e
  have hbound (n : ℤ) (hn : m ≤ n) := hsmall γ hγ (hγg.trans hg1) P hP ν m c₁ hc₁ hc₁₁
    hh h₀ hh₀ hh₀₄ e he n hn
  have hprem : 2 * shellExpectedResponseAt μ (m + h) s e ≤ 1 / 2 :=
    (hbound (m + h) (by omega)).2
  obtain ⟨hl, hu, hJ⟩ := shell_meanDefect_small_response hP hκ ν.1 ν.2 (m + h) s
    (effectiveDiffusivity P hP m ν).2 e he hprem
  obtain ⟨hpos, hneg⟩ := restored_block_effectiveConductivity hP m h h₀ (by omega) (by omega) ν
  obtain ⟨hrl, hru⟩ := hrestored γ hγ (hγg.trans hg2) P hP c₁ m ν hc₁₁ hh
  refine ⟨?_, hl, hu, ?_, hpos, hneg, hrl, hru⟩
  · intro z n hn J
    obtain ⟨hi, hI⟩ := block_response_openCube_integrable hP hκ ν z n p q
    refine ⟨hi, hI.trans_le ((hbound n hn).1.trans ?_)⟩
    have h : 0 ≤ C * c₁ * Real.sqrt γ := by positivity
    linarith only [h]
  · have hb := mul_le_mul_of_nonneg_left (hbound (m + h) (by omega)).1 (by norm_num : (0 : ℝ) ≤ 2)
    exact hJ.trans (hb.trans_eq (by ring))

end SpontaneousStochasticity.Composite
