module

public import SpontaneousStochasticity.Defect.LocalDefect
import SpontaneousStochasticity.Defect.TraceEstimate
import SpontaneousStochasticity.Grad.AnnealedIntegrability
import Homogenization.Geometry.TriadicCubeTranslation

/-! # The expected single-cube defect in terms of the directional mean response -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book MeasureTheory
open Grad

/-- At the effective reference scalar every translated cube has expected
defect at most (2d) times the directional mean defect. -/
theorem finiteCutoff_integral_cube_defect_le {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (Q : TriadicCube d) :
    let μ := shellSkewCoeffLaw P ν hκ
    let s := shellEffectiveConductivity μ
    let D := fun ω => Ch02.normalizedBlockResponseMax Q (finiteRangeCoeffFamily hκ ν ω) (scalarMatrix s)
    Integrable D P.toMeasure ∧
      (∫ ω, D ω ∂P.toMeasure) ≤ 2 * (d : ℝ) * shellMeanDefect μ Q.scale := by
  intro μ s D
  let a (ω : ShellSequence d) := skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
  let H (U : Set (Vec d)) (b : RegCoeffField d) :=
    let M := coarseBlockMatrix U b.toFun
    Matrix.trace (s⁻¹ • M.upperLeft + s • M.lowerRight - scalarMatrix 2)
  let Q₀ := originCube d Q.scale
  have hs : 0 < s := (shell_effectiveConductivity_limit hP hκ ν.1 ν.2).1
  have ha : Measurable a := (measurable_skewRegCoeff ν).comp (measurable_shellSkewContinuous hκ)
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 inferInstance
  have hblock (R : TriadicCube d) (i j : BlockCoord d) :
      Integrable (fun b : RegCoeffField d => toFullBlockMat (coarseBlockMatrix (cubeSet R) b.toFun) i j) μ :=
    ((integrable_shell_coarseBlocks hP hκ ν.1 ν.2 R).eval i).eval j
  have hTr (R : TriadicCube d) (i : Fin d) :
      Integrable (fun b : RegCoeffField d =>
        s⁻¹ * (coarseBlockMatrix (cubeSet R) b.toFun).upperLeft i i +
          s * (coarseBlockMatrix (cubeSet R) b.toFun).lowerRight i i - 2) μ :=
    (((hblock R (.inl i) (.inl i)).const_mul s⁻¹).add
      ((hblock R (.inr i) (.inr i)).const_mul s)).sub (integrable_const 2)
  have he (R : TriadicCube d) (b : RegCoeffField d) :
      H (cubeSet R) b = ∑ i : Fin d,
        (s⁻¹ * (coarseBlockMatrix (cubeSet R) b.toFun).upperLeft i i +
          s * (coarseBlockMatrix (cubeSet R) b.toFun).lowerRight i i - 2) := by
    simp [H, Matrix.trace, scalarMatrix]
  have hH (R : TriadicCube d) : Integrable (H (cubeSet R)) μ := by
    exact (integrable_finsetSum _ (fun i _ => hTr R i)).congr (Filter.Eventually.of_forall (fun b => (he R b).symm))
  have hpoint (ω : ShellSequence d) : D ω ≤ H (cubeSet Q) (a ω) := by
    have hh := finiteCutoff_cube_defect_le_trace Q (finiteRangeCoeffFamily hκ ν ω) ⟨s, hs⟩
    have hQ :=
      Ch04.RestrictionLawCarrier.coarseBlockMatrix_cubeSet_eq_ch02_coarseBlockMatrix_of_aelocallyUniformlyEllipticField
        (skewRegCoeff_locallyUniformlyElliptic ν ν.2
          (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)) Q
    change D ω ≤ _
    unfold H
    rw [hQ]
    dsimp only
    rw [Ch02.coarseBlockMatrix_upperLeft, Ch02.coarseBlockMatrix_lowerRight]
    exact hh
  have hDn (ω : ShellSequence d) : 0 ≤ D ω :=
    Ch02.normalizedBlockResponseMax_nonneg Q (finiteRangeCoeffFamily hκ ν ω) (scalarMatrix s)
  obtain ⟨Y, hY, hDY⟩ := finiteCutoff_exists_local_defect hκ ν Q ⟨s, hs⟩
  have hres : Measurable (fun (ω : ShellSequence d) (x : cubeSet Q) => κ ω x.1) :=
    Measurable.of_eval (fun x => (measurable_pi_apply x.1).comp hκ.1)
  have hYm : Measurable Y := hY.mono hres.comap_le le_rfl
  have hDa : AEStronglyMeasurable D P.toMeasure := (hYm.aestronglyMeasurable).congr hDY.symm
  have hHa : Integrable (H (cubeSet Q) ∘ a) P.toMeasure :=
    (hH Q).comp_measurable ha
  have hDi : Integrable D P.toMeasure := hHa.mono' hDa (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hDn ω)]
    exact hpoint ω)
  refine ⟨hDi, (integral_mono hDi hHa hpoint).trans_eq ?_⟩
  change (∫ ω, H (cubeSet Q) (a ω) ∂P.toMeasure) = _
  rw [← integral_map ha.aemeasurable (hH Q).aestronglyMeasurable]
  change (∫ b, H (cubeSet Q) b ∂μ) = _
  let z := triadicCubeShift Q
  have htrans :
      (fun b : RegCoeffField d => H (cubeSet Q) b) =
        H (cubeSet Q₀) ∘ translateReg z := by
    funext b
    change H (cubeSet Q) b = H (cubeSet Q₀) (translateReg z b)
    unfold H
    rw [cubeSet_eq_translateSet_originCube_of_triadicCube,
      coarseBlockMatrix_translateSet_eq_translateCoeffField]
    rfl
  rw [htrans]
  change (∫ b, H (cubeSet Q₀) (translateReg z b) ∂μ) = _
  have hmap : Measure.map (translateReg z) μ = μ := shellSkewCoeffLaw_stationary hP ν hκ z
  have hm : AEStronglyMeasurable (H (cubeSet Q₀)) (Measure.map (translateReg z) μ) :=
    hmap.symm ▸ (hH Q₀).aestronglyMeasurable
  rw [← integral_map (measurable_translateReg z).aemeasurable hm, hmap]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hTr Q₀ i)]
  have hscl := shell_annealed_scalar_blocks hP hκ ν.1 ν.2 Q.scale
  have hB (i : Fin d) :
      (∫ b : RegCoeffField d, (coarseBlockMatrix (cubeSet Q₀) b.toFun).upperLeft i i ∂μ) =
        shellAnnealedB μ Q.scale := by
    have hh := congrArg (fun M : Mat d => M i i) hscl.1
    simpa [Ch04.annealedBAtScale, Ch04.annealedB] using hh
  have hS (i : Fin d) :
      (∫ b : RegCoeffField d, (coarseBlockMatrix (cubeSet Q₀) b.toFun).lowerRight i i ∂μ) =
        shellAnnealedInverseStar μ Q.scale := by
    have hh := congrArg (fun M : Mat d => M i i) hscl.2.1
    simpa [Ch04.annealedSigmaStarInvAtScale] using hh
  have hsum : (∑ i : Fin d, ∫ b : RegCoeffField d,
        (s⁻¹ * (coarseBlockMatrix (cubeSet Q₀) b.toFun).upperLeft i i +
          s * (coarseBlockMatrix (cubeSet Q₀) b.toFun).lowerRight i i - 2) ∂μ) =
      ∑ _i : Fin d, (s⁻¹ * shellAnnealedB μ Q.scale + s * shellAnnealedInverseStar μ Q.scale - 2) := by
    apply Finset.sum_congr rfl
    intro i _
    have hiB : Integrable (fun b : RegCoeffField d =>
        s⁻¹ * (coarseBlockMatrix (cubeSet Q₀) b.toFun).upperLeft i i) μ :=
      (hblock Q₀ (.inl i) (.inl i)).const_mul s⁻¹
    have hiS : Integrable (fun b : RegCoeffField d =>
        s * (coarseBlockMatrix (cubeSet Q₀) b.toFun).lowerRight i i) μ :=
      (hblock Q₀ (.inr i) (.inr i)).const_mul s
    calc
      _ = (∫ b : RegCoeffField d, s⁻¹ * (coarseBlockMatrix (cubeSet Q₀) b.toFun).upperLeft i i +
            s * (coarseBlockMatrix (cubeSet Q₀) b.toFun).lowerRight i i ∂μ) -
          (∫ _ : RegCoeffField d, (2 : ℝ) ∂μ) :=
        integral_sub (hiB.add hiS) (integrable_const 2)
      _ = ((∫ b : RegCoeffField d, s⁻¹ * (coarseBlockMatrix (cubeSet Q₀) b.toFun).upperLeft i i ∂μ) +
          (∫ b : RegCoeffField d, s * (coarseBlockMatrix (cubeSet Q₀) b.toFun).lowerRight i i ∂μ)) -
          (∫ _ : RegCoeffField d, (2 : ℝ) ∂μ) :=
        congrArg (fun x : ℝ => x - (∫ _ : RegCoeffField d, (2 : ℝ) ∂μ)) (integral_add hiB hiS)
      _ = _ := by
        rw [integral_const_mul, integral_const_mul, hB i, hS i, integral_const, probReal_univ, one_smul]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  unfold shellMeanDefect
  change _ = 2 * (d : ℝ) * ((shellAnnealedB μ Q.scale / s +
    s * shellAnnealedInverseStar μ Q.scale - 2) / 2)
  ring

end SpontaneousStochasticity.Defect
