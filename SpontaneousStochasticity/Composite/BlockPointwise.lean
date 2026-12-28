module

public import SpontaneousStochasticity.Composite.BlockResponseTransport
public import SpontaneousStochasticity.Composite.BlockGauges
public import SpontaneousStochasticity.Composite.BlockMajorant
public import SpontaneousStochasticity.Composite.BlockBaseDefect
public import Algsuperdiff.Section3.Provider.Stream.ShellSum
import SpontaneousStochasticity.Tiling.Maximum
import Algsuperdiff.Section3.Provider.Localization.AdjointInjection
import Algsuperdiff.Section4.Provider.Annular.ValueBridge
import Algsuperdiff.Section4.Provider.Annular.TransposeError
import Algsuperdiff.Section4.Provider.Proportion.G2Locality

/-! # The pointwise majorant on all descendants of a base tile -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Section24 Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section3.Provider.Localization
open Homogenization Homogenization.Book.Ch02 SpontaneousStochasticity.Blocks

private theorem sensitivity_increasing {C H H' L K K' E : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hHH : H ≤ H') (hKK : K ≤ K') :
    C * (1 + H * L) ^ (1 / 255 : ℝ) * E ^ 2 +
      C * (1 + H * L) ^ (1 / 255 : ℝ) * (L * K ^ 2) +
      C * H ^ 2 + C * min 1 (H * L) ^ 2 ≤
    C * (1 + H' * L) ^ (1 / 255 : ℝ) * E ^ 2 +
      C * (1 + H' * L) ^ (1 / 255 : ℝ) * (L * K' ^ 2) +
      C * H' ^ 2 + C * min 1 (H' * L) ^ 2 := by
  have hH' : 0 ≤ H' := hH.trans hHH
  have hHL := mul_le_mul_of_nonneg_right hHH hL
  have hA := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + H * L)
    (add_le_add_right hHL 1) (by norm_num : (0 : ℝ) ≤ 1 / 255)
  have hA' := mul_le_mul_of_nonneg_left hA hC
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact mul_le_mul_of_nonneg_right hA' (sq_nonneg _)
  · exact mul_le_mul hA'
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK hKK 2) hL)
      (mul_nonneg hL (sq_nonneg _))
      (mul_nonneg hC (Real.rpow_nonneg (by positivity : 0 ≤ 1 + H' * L) _))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH hHH 2) hC
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_min zero_le_one (mul_nonneg hH hL)) (min_le_min le_rfl hHL) 2) hC

private theorem block_scale_neg (d : ℕ) (c : ℝ) (f : ShellField d) :
    ShellField.scale c (ShellField.negate f) = ShellField.negate (ShellField.scale c f) := by
  apply ShellField.ext
  intro x
  rw [ShellField.scale_apply, ShellField.negate_apply, ShellField.negate_apply,
    ShellField.scale_apply, smul_neg]

private theorem cutoff_upperEllipticity_negate {d : ℕ} (M : ABKModel d) (m : ℤ)
    (Q : TriadicCube d) (s : ℝ) (q : Book.Ch02.MultiscaleExponent) (ω : Cutoff.CutoffSample d) :
    LambdaSq Q s q (Cutoff.coefficientCutoffTriadicCoeffFamily M m (Cutoff.negateCutoffSample ω)) =
      LambdaSq Q s q (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω) := by
  rw [LambdaSq_eq_ofAEEq (coefficientCutoffTriadicCoeffFamily_negateCutoffSample_aeEq M m ω),
    Algsuperdiff.Section3.Provider.CoarseEllipticity.LambdaSq_adjointFamily]

private theorem block_physical_sensitivity {d : ℕ} [NeZero d] (M : ABKModel d)
    {gamma : ℝ} (hg : 0 < gamma) (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h)
    (W U : TriadicCube d) (hUW : openCubeSet U ⊆ openCubeSet W)
    (ω : OmegaReg d gamma) (e : Vec d) {C : ℝ} (hC : 0 < C)
    (hsens : let ω₀ := Gauge.cutoffSampleOfOmegaReg hg ω
      let S := Annealed.sigmaBar M m
      let k := incrementUnitCube₂ U (m + h₀) (m + h) ω₀
      let a := unitRescaledCutoffCoeff M U m ω₀
      let L := S.1 * (lambdaSq U (1 / 512) (.finite 2)
        (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω₀))⁻¹
      let H := S.1⁻¹ * incrementOscGauge₂ U (m + h₀) (m + h) ω₀
      let K := S.1⁻¹ * k.valueL2
      let E := HomogenizationErrorOnCube U (1 / 512) (.finite 2) (.finite 2)
        (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω₀) (scalarMatrix S.1)
      responseJ (cubeDomain (originCube d 0))
        (perturbCoeffOn (cubeDomain (originCube d 0)) a k.toLInfSkewMatrixFieldOn 1)
        ((Real.sqrt S.1)⁻¹ • e) (Real.sqrt S.1 • e)
        ≤ C * Real.rpow (1 + H * L) (1 / 255) * E ^ 2 +
          C * Real.rpow (1 + H * L) (1 / 255) * (L * K ^ 2) +
          C * H ^ 2 + C * min 1 (H * L) ^ 2) :
    let ω₀ := Gauge.cutoffSampleOfOmegaReg hg ω
    let S := Annealed.sigmaBar M m
    let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m ω₀
    let b := composite_neutralBlockFamily ⟨M.nu, M.nu_pos⟩ m h h₀ ω.1
    let B := ShellField.scale S.1⁻¹
      (Algsuperdiff.Section3.Provider.Stream.shellIncrement ω₀.1 (m + h₀) (m + h))
    let H := blockDerivativeSize U.scale (cubeBasePoint U) B
    let K := skewSupNorm (openCubeSet W) B
    let L := S.1 * (lambdaSq U (1 / 512) (.finite 2) a)⁻¹
    let E := HomogenizationErrorOnCube U (1 / 512) (.finite 2) (.finite 2) a (scalarMatrix S.1)
    responseJ (cubeDomain U) (b.coeffOn U) ((Real.sqrt S.1)⁻¹ • e) (Real.sqrt S.1 • e) ≤
      C * (1 + H * L) ^ (1 / 255 : ℝ) * E ^ 2 +
      C * (1 + H * L) ^ (1 / 255 : ℝ) * (L * K ^ 2) + C * H ^ 2 + C * min 1 (H * L) ^ 2 := by
  intro ω₀ S a b B H K L E
  let f := Algsuperdiff.Section3.Provider.Stream.shellIncrement ω₀.1 (m + h₀) (m + h)
  let H₀ := S.1⁻¹ * incrementOscGauge₂ U (m + h₀) (m + h) ω₀
  let K₀ := S.1⁻¹ * (incrementUnitCube₂ U (m + h₀) (m + h) ω₀).valueL2
  have hhH : H₀ ≤ H := composite_block_oscGauge_le U f S
  have hhK : K₀ ≤ K := by
    have h := composite_block_valueGauge_le U W hUW f S
    have hfun : (B : Vec d → Matrix (Fin d) (Fin d) ℝ) = fun x => S.1⁻¹ • f x := by
      funext x
      exact ShellField.scale_apply _ _ _
    change S.1⁻¹ * (cubeUnitCube U f).valueL2 ≤ _
    simpa only [K, hfun] using h
  have hH₀ : 0 ≤ H₀ := mul_nonneg (inv_nonneg.mpr S.2.le) (incrementOscGauge₂_nonneg U _ _ _)
  have hK₀ : 0 ≤ K₀ := mul_nonneg (inv_nonneg.mpr S.2.le)
    (Algsuperdiff.Section4.Provider.Annular.valueL2_nonneg _)
  have hL : 0 ≤ L := mul_nonneg S.2.le (inv_nonneg.mpr (lambdaSq_nonneg U a (by norm_num) (by norm_num)))
  rw [composite_neutralBlock_response_unitCube M hg U m h h₀ hh₀ hh ω]
  exact hsens.trans (sensitivity_increasing hC.le hH₀ hK₀ hL (E := E) hhH hhK)

/-- The sensitivity bound on a physical subcube, including both orientations.
The value gauge is taken on the containing tile. -/
theorem composite_block_scalar_sensitivity {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) {γ : ℝ} (hg : 0 < γ) (m h h₀ : ℤ)
      (_hh₀ : 0 ≤ h₀) (_hh : h₀ ≤ h) (W U : TriadicCube d),
      openCubeSet U ⊆ openCubeSet W → ∀ (ω : OmegaReg d γ) (e : Vec d), vecNorm e = 1 →
      let ω₀ := Gauge.cutoffSampleOfOmegaReg hg ω
      let S := Annealed.sigmaBar M m
      let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m ω₀
      let b := (composite_neutralBlockFamily ⟨M.nu, M.nu_pos⟩ m h h₀ ω.1).coeffOn U
      let B := ShellField.scale S.1⁻¹
        (Algsuperdiff.Section3.Provider.Stream.shellIncrement ω₀.1 (m + h₀) (m + h))
      let H := blockDerivativeSize U.scale (cubeBasePoint U) B
      let K := skewSupNorm (openCubeSet W) B
      let L := S.1 * (lambdaSq U (1 / 512) (.finite 2) a)⁻¹
      let E := HomogenizationErrorOnCube U (1 / 512) (.finite 2) (.finite 2) a (scalarMatrix S.1)
      let R := C * (1 + H * L) ^ (1 / 255 : ℝ) * E ^ 2 +
        C * (1 + H * L) ^ (1 / 255 : ℝ) * (L * K ^ 2) + C * H ^ 2 + C * min 1 (H * L) ^ 2
      responseJ (cubeDomain U) b ((Real.sqrt S.1)⁻¹ • e) (Real.sqrt S.1 • e) ≤ R ∧
        responseJ (cubeDomain U) b.transpose ((Real.sqrt S.1)⁻¹ • e) (Real.sqrt S.1 • e) ≤ R := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hbound⟩ := composite_block_tile_sensitivity hd
  refine ⟨C, hC, ?_⟩
  intro M γ hg m h h₀ hh₀ hh W U hUW ω e he ω₀ S a b B H K L E R
  refine ⟨block_physical_sensitivity M hg m h h₀ hh₀ hh W U hUW ω e hC
    (hbound M U m h h₀ ω₀ e he), ?_⟩
  let ω' := Gauge.negateOmegaReg ω
  let o' := Cutoff.negateCutoffSample ω₀
  have ho : Gauge.cutoffSampleOfOmegaReg hg ω' = o' := Subtype.ext rfl
  have h' := block_physical_sensitivity M hg m h h₀ hh₀ hh W U hUW ω' e hC
    (hbound M U m h h₀ (Gauge.cutoffSampleOfOmegaReg hg ω') e he)
  dsimp only at h'
  rw [ho] at h'
  have hB : ShellField.scale S.1⁻¹
      (Algsuperdiff.Section3.Provider.Stream.shellIncrement o'.1 (m + h₀) (m + h)) = ShellField.negate B := by
    change ShellField.scale S.1⁻¹ (Algsuperdiff.Section3.Provider.Stream.shellIncrement
      (ShellField.negateSequence ω₀.1) (m + h₀) (m + h)) = _
    rw [shellIncrement_negateSequence, block_scale_neg]
  have hE : HomogenizationErrorOnCube U (1 / 512) (.finite 2) (.finite 2)
      (Cutoff.coefficientCutoffTriadicCoeffFamily M m o') (scalarMatrix S.1) = E := by
    rw [HomogenizationErrorOnCube_eq_ofAEEq (coefficientCutoffTriadicCoeffFamily_negateCutoffSample_aeEq M m ω₀)]
    exact Algsuperdiff.Section4.Provider.Annular.homogenizationErrorOnCube_adjointFamily
      a U (1 / 512) (.finite 2) (.finite 2) S.2
  rw [hB, composite_blockDerivativeSize_negate, composite_skewSupNorm_negate, lambdaSq_negateCutoffSample, hE] at h'
  rw [← responseJ_eq_ofAEEq (composite_neutralBlock_adjoint hg U ⟨M.nu, M.nu_pos⟩ m h h₀ hh₀ hh ω)]
  exact h'

private theorem block_response_bound_from_sensitivity {d : ℕ} [NeZero d] (M : ABKModel d)
    {gamma : ℝ} (hg : 0 < gamma) (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h)
    (W U : TriadicCube d) (j : ℕ) (hU : U ∈ descendantsAtScale W (W.scale - (j : ℤ)))
    (ω : OmegaReg d gamma) (e : Vec d) {C : ℝ} (hC : 0 < C)
    (hsens : let ω₀ := Gauge.cutoffSampleOfOmegaReg hg ω
      let S := Annealed.sigmaBar M m
      let k := incrementUnitCube₂ U (m + h₀) (m + h) ω₀
      let a := unitRescaledCutoffCoeff M U m ω₀
      let L := S.1 * (lambdaSq U (1 / 512) (.finite 2)
        (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω₀))⁻¹
      let H := S.1⁻¹ * incrementOscGauge₂ U (m + h₀) (m + h) ω₀
      let K := S.1⁻¹ * k.valueL2
      let E := HomogenizationErrorOnCube U (1 / 512) (.finite 2) (.finite 2)
        (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω₀) (scalarMatrix S.1)
      responseJ (cubeDomain (originCube d 0))
        (perturbCoeffOn (cubeDomain (originCube d 0)) a k.toLInfSkewMatrixFieldOn 1)
        ((Real.sqrt S.1)⁻¹ • e) (Real.sqrt S.1 • e)
        ≤ C * Real.rpow (1 + H * L) (1 / 255) * E ^ 2 +
          C * Real.rpow (1 + H * L) (1 / 255) * (L * K ^ 2) +
          C * H ^ 2 + C * min 1 (H * L) ^ 2) :
    let ω₀ := Gauge.cutoffSampleOfOmegaReg hg ω
    let S := Annealed.sigmaBar M m
    let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m ω₀
    let b := composite_neutralBlockFamily ⟨M.nu, M.nu_pos⟩ m h h₀ ω.1
    let B := ShellField.scale S.1⁻¹ (Algsuperdiff.Section3.Provider.Stream.shellIncrement ω₀.1 (m + h₀) (m + h))
    let HW := blockDerivativeSize W.scale (cubeBasePoint W) B
    let KW := skewSupNorm (openCubeSet W) B
    let Lminus := S.1 * (lambdaSq W (1 / 512) (.finite 2) a)⁻¹
    let Lplus := S.1⁻¹ * LambdaSq W (1 / 512) (.finite 2) a
    responseJ (cubeDomain U) (b.coeffOn U) ((Real.sqrt S.1)⁻¹ • e) (Real.sqrt S.1 • e) ≤
      (2 * C) * (3 : ℝ) ^ ((j : ℝ) / 128) * blockDefectMajorant HW Lminus Lplus KW := by
  intro ω₀ S a b B HW KW Lminus Lplus
  let HU := blockDerivativeSize U.scale (cubeBasePoint U) B
  let E := HomogenizationErrorOnCube U (1 / 512) (.finite 2) (.finite 2) a (scalarMatrix S.1)
  have hUW := openCubeSet_subset_of_mem_descendantsAtScale (sub_le_self W.scale (Int.natCast_nonneg j)) hU
  have hl (Q : TriadicCube d) : 0 ≤ S.1 * (lambdaSq Q (1 / 512) (.finite 2) a)⁻¹ :=
    mul_nonneg S.2.le (inv_nonneg.mpr (lambdaSq_nonneg Q a (by norm_num) (by norm_num)))
  have hp : 0 ≤ Lplus := mul_nonneg (inv_nonneg.mpr S.2.le)
    (LambdaSq_nonneg W a (by norm_num) (by norm_num))
  have hH := composite_blockDerivativeSize_descendant W U j hU B
  have hH' : HU ≤ (3 : ℝ) ^ (-(j : ℝ)) * HW := by
    rw [← Int.cast_natCast, ← Int.cast_neg, Real.rpow_intCast]
    exact hH
  obtain ⟨hL, hE⟩ := composite_block_descendant_base W U j hU a S
  have hE' : E ^ 2 ≤ 2 * (3 : ℝ) ^ ((j : ℝ) / 256) * (Lplus + Lminus) := by
    refine hE.trans ?_
    have hnn : 0 ≤ (3 : ℝ) ^ ((j : ℝ) / 256) * (Lplus + Lminus) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (add_nonneg hp (hl W))
    linarith only [hnn]
  have hmaj := block_sensitivity_le_majorant (K := KW) j hC.le (composite_blockDerivativeSize_nonneg U B) (hl U)
    (composite_blockDerivativeSize_nonneg W B) (hl W) hp hH' hL hE'
  exact (block_physical_sensitivity M hg m h h₀ hh₀ hh W U hUW ω e hC hsens).trans hmaj

/-- For each depth below a base tile, the doubled response of the neutral
block has the specified one-tile majorant. The adjoint estimate follows by
reversing all shells, which leaves all four majorant inputs unchanged. -/
theorem composite_block_defect_majorant {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) {gamma : ℝ} (hg : 0 < gamma)
      (m h h₀ : ℤ) (_hh₀ : 0 ≤ h₀) (_hh : h₀ ≤ h) (W U : TriadicCube d) (j : ℕ),
      W.scale = m → U ∈ descendantsAtScale W (W.scale - (j : ℤ)) → ∀ ω : OmegaReg d gamma,
      let ω₀ := Gauge.cutoffSampleOfOmegaReg hg ω
      let S := Annealed.sigmaBar M m
      let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m ω₀
      let b := composite_neutralBlockFamily ⟨M.nu, M.nu_pos⟩ m h h₀ ω.1
      let B := ShellField.scale S.1⁻¹ (Algsuperdiff.Section3.Provider.Stream.shellIncrement ω₀.1 (m + h₀) (m + h))
      let HW := blockDerivativeSize W.scale (cubeBasePoint W) B
      let KW := skewSupNorm (openCubeSet W) B
      let Lminus := S.1 * (lambdaSq W (1 / 512) (.finite 2) a)⁻¹
      let Lplus := S.1⁻¹ * LambdaSq W (1 / 512) (.finite 2) a
      normalizedBlockResponseMax U b (scalarMatrix S.1) ≤
        C * (3 : ℝ) ^ ((j : ℝ) / 128) * blockDefectMajorant HW Lminus Lplus KW := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hresp⟩ := composite_block_tile_sensitivity hd
  refine ⟨2 * C, mul_pos (by norm_num) hC, ?_⟩
  intro M gamma hg m h h₀ hh₀ hh W U j _ hU ω ω₀ S a b B HW KW Lminus Lplus
  obtain ⟨e, he, hj | hj⟩ := Tiling.tiling_cubeDefect_attained_scalar U b S
  all_goals
    have hn : vecNorm e = 1 := by
      apply le_antisymm
      · exact le_of_sq_le_sq (by rw [vecNorm_sq_eq_vecNormSq, he, one_pow]) zero_le_one
      · exact le_of_sq_le_sq (by rw [vecNorm_sq_eq_vecNormSq, he, one_pow]) (vecNorm_nonneg _)
  · rw [hj]
    exact block_response_bound_from_sensitivity M hg m h h₀ hh₀ hh W U j hU ω e hC
      (hresp M U m h h₀ ω₀ e hn)
  · let ω' := Gauge.negateOmegaReg ω
    let o' := Cutoff.negateCutoffSample ω₀
    have ho : Gauge.cutoffSampleOfOmegaReg hg ω' = o' := Subtype.ext rfl
    have h' := block_response_bound_from_sensitivity M hg m h h₀ hh₀ hh W U j hU ω' e hC
      (hresp M U m h h₀ (Gauge.cutoffSampleOfOmegaReg hg ω') e hn)
    dsimp only at h'
    rw [ho] at h'
    have hB : ShellField.scale S.1⁻¹ (Algsuperdiff.Section3.Provider.Stream.shellIncrement o'.1 (m + h₀) (m + h)) =
        ShellField.negate B := by
      change ShellField.scale S.1⁻¹
        (Algsuperdiff.Section3.Provider.Stream.shellIncrement (ShellField.negateSequence ω₀.1) (m + h₀) (m + h)) = _
      rw [shellIncrement_negateSequence, block_scale_neg]
    rw [hB, composite_blockDerivativeSize_negate, composite_skewSupNorm_negate,
      cutoff_upperEllipticity_negate, lambdaSq_negateCutoffSample] at h'
    rw [hj, ← responseJ_eq_ofAEEq (composite_neutralBlock_adjoint hg U ⟨M.nu, M.nu_pos⟩
      m h h₀ hh₀ hh ω)]
    exact h'

/-- The base-tile response retains the vanishing minimum term in the
sensitivity estimate. Its pointwise bound can therefore be averaged
without introducing a constant of order one. -/
theorem composite_block_base_response_bound {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) {γ : ℝ} (hg : 0 < γ)
      (m h h₀ : ℤ) (_hh₀ : 0 ≤ h₀) (_hh : h₀ ≤ h) (W : TriadicCube d)
      (ω : OmegaReg d γ) (e : Vec d), vecNorm e = 1 →
      let ω₀ := Gauge.cutoffSampleOfOmegaReg hg ω
      let S := Annealed.sigmaBar M m
      let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m ω₀
      let b := composite_neutralBlockFamily ⟨M.nu, M.nu_pos⟩ m h h₀ ω.1
      let B := ShellField.scale S.1⁻¹
        (Algsuperdiff.Section3.Provider.Stream.shellIncrement ω₀.1 (m + h₀) (m + h))
      let H := blockDerivativeSize W.scale (cubeBasePoint W) B
      let K := skewSupNorm (openCubeSet W) B
      let L := S.1 * (lambdaSq W (1 / 512) (.finite 2) a)⁻¹
      let X := (HomogenizationErrorOnCube W (1 / 512) .infinity (.finite 2) a (scalarMatrix S.1)) ^ 2
      responseJ (cubeDomain W) (b.coeffOn W) ((Real.sqrt S.1)⁻¹ • e) (Real.sqrt S.1 • e) ≤
        C * ((1 + H * L) * (X + L * K ^ 2) + H ^ 2 * (1 + L ^ 2)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hbound⟩ := composite_block_tile_sensitivity hd
  refine ⟨C, hC, ?_⟩
  intro M γ hg m h h₀ hh₀ hh W ω e he ω₀ S a b B H K L X
  let E := HomogenizationErrorOnCube W (1 / 512) (.finite 2) (.finite 2) a (scalarMatrix S.1)
  have hL : 0 ≤ L := mul_nonneg S.2.le (inv_nonneg.mpr (lambdaSq_nonneg W a (by norm_num) (by norm_num)))
  have hH : 0 ≤ H := composite_blockDerivativeSize_nonneg W B
  have hE : E ^ 2 ≤ X :=
    pow_le_pow_left₀
      (Algsuperdiff.Section4.Provider.Proportion.homogenizationErrorOnCube_two_two_nonneg W
        (by norm_num) a (scalarMatrix S.1))
      (composite_defect_rms_le_max W a (scalarMatrix S.1) (by norm_num)) 2
  have hA : (1 + H * L) ^ (1 / 255 : ℝ) ≤ 1 + H * L :=
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (mul_nonneg hH hL))
      (by norm_num : (1 / 255 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hmin : min 1 (H * L) ^ 2 ≤ (H * L) ^ 2 :=
    pow_le_pow_left₀ (le_min zero_le_one (mul_nonneg hH hL)) (min_le_right _ _) 2
  refine (block_physical_sensitivity M hg m h h₀ hh₀ hh W W (fun _ hx => hx) ω e hC
    (hbound M W m h h₀ ω₀ e he)).trans ?_
  calc
    _ ≤ (C * (1 + H * L) * X + C * (1 + H * L) * (L * K ^ 2)) +
        C * H ^ 2 + C * (H * L) ^ 2 := by
      refine add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl) (mul_le_mul_of_nonneg_left hmin hC.le)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hA hC.le) hE (sq_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hC.le) (by positivity)
    _ = _ := by ring

end SpontaneousStochasticity.Composite
