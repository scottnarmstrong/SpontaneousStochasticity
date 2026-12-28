module

public import Algsuperdiff.Section3.Provider.Besov.SmallScaleTail
public import SpontaneousStochasticity.Grad.MeanDefect
import SpontaneousStochasticity.Grad.AnnealedIntegrability

/-! # Optimizer energy and the annealed mean gradient -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book MeasureTheory
open Algsuperdiff.Section3.Provider.Besov
open Grad

/-- The optimizer energy is twice the response, and its mean gradient
on its own cube is the ABK coarse scale-separation vector. -/
theorem finiteCutoff_optimizer_identities {d : ℕ} [NeZero d] (a : RegCoeffField d)
    (ha : Ch04.AELocallyUniformlyEllipticField a) (Q : TriadicCube d) (p q : Vec d) :
    maximizerEnergyL2Norm a ha Q p q ^ 2 =
        2 * Ch04.restrictionResponseJObservableCubeSet Q p q a ∧
      Ch04.canonicalScalarResponseGradientAverageCubeSet Q Q p q a.toFun =
        coarseScaleSeparation a ha Q p q :=
  ⟨(sq_maximizerEnergyL2Norm a ha Q p q).trans
      (maximizerEnergyL2NormSq_eq_two_mul_restrictionResponseJObservableCubeSet a ha Q p q),
    (coarseScaleSeparation_eq_canonicalScalarResponseGradientAverageCubeSet a ha Q p q).symm⟩

/-- The optimizer mean is the linear response of the two lower blocks. -/
theorem finiteCutoff_coarseScaleSeparation_eq_blocks {d : ℕ} [NeZero d] (a : RegCoeffField d)
    (ha : Ch04.AELocallyUniformlyEllipticField a) (Q : TriadicCube d) (p q : Vec d) :
    coarseScaleSeparation a ha Q p q =
      matVecMul (coarseBlockMatrix (cubeSet Q) a.toFun).lowerRight q -
        matVecMul (coarseBlockMatrix (cubeSet Q) a.toFun).lowerLeft p - p := by
  let U := Ch02.cubeDomain Q
  let A := (Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField a ha).coeffOn Q
  rw [Ch04.RestrictionLawCarrier.coarseBlockMatrix_cubeSet_eq_ch02_coarseBlockMatrix_of_aelocallyUniformlyEllipticField ha Q]
  change matVecMul (Ch02.sigmaStarInvCoarse U A) (q + matVecMul (Ch02.kappaCoarse U A) p) - p =
    matVecMul (Ch02.coarseBlockMatrix U A).lowerRight q -
      matVecMul (Ch02.coarseBlockMatrix U A).lowerLeft p - p
  rw [Ch02.coarseBlockMatrix_lowerRight, Ch02.coarseBlockMatrix_lowerLeft, matVecMul_add,
    neg_matVecMul, ← matVecMul_mul, sub_neg_eq_add]

/-- At the origin, the annealed optimizer gradient is obtained from the scalar inverse-star block. -/
theorem finiteCutoff_integral_mean_gradient {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (n : ℤ) (p q : Vec d) :
    let a := fun ω => skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
    let ha := fun ω => skewRegCoeff_locallyUniformlyElliptic ν ν.2
      (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)
    let ζ := fun ω => coarseScaleSeparation (a ω) (ha ω) (originCube d n) p q
    Integrable ζ P.toMeasure ∧
      (∫ ω, ζ ω ∂P.toMeasure) =
        shellAnnealedInverseStar (shellSkewCoeffLaw P ν hκ) n • q - p := by
  intro a ha ζ
  let μ := shellSkewCoeffLaw P ν hκ
  let Q := originCube d n
  let B (b : RegCoeffField d) := coarseBlockMatrix (cubeSet Q) b.toFun
  let H (b : RegCoeffField d) := matVecMul (B b).lowerRight q - matVecMul (B b).lowerLeft p - p
  have haM : Measurable a := (measurable_skewRegCoeff ν).comp (measurable_shellSkewContinuous hκ)
  have he (ω : ShellSequence d) : ζ ω = H (a ω) :=
    finiteCutoff_coarseScaleSeparation_eq_blocks (a ω) (ha ω) Q p q
  have hfull := integrable_shell_coarseBlocks hP hκ ν.1 ν.2 Q
  have hentry (s t : BlockCoord d) :
      Integrable (fun b : RegCoeffField d => toFullBlockMat (B b) s t) μ :=
    (hfull.eval s).eval t
  have hright (i j : Fin d) : Integrable (fun b => (B b).lowerRight i j) μ :=
    hentry (.inr i) (.inr j)
  have hleft (i j : Fin d) : Integrable (fun b => (B b).lowerLeft i j) μ :=
    hentry (.inr i) (.inl j)
  have hVright (i : Fin d) : Integrable (fun b => matVecMul (B b).lowerRight q i) μ := by
    change Integrable (fun b => ∑ j : Fin d, (B b).lowerRight i j * q j) μ
    exact integrable_finsetSum _ (fun j _ => (hright i j).mul_const (q j))
  have hVleft (i : Fin d) : Integrable (fun b => matVecMul (B b).lowerLeft p i) μ := by
    change Integrable (fun b => ∑ j : Fin d, (B b).lowerLeft i j * p j) μ
    exact integrable_finsetSum _ (fun j _ => (hleft i j).mul_const (p j))
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff haM.aemeasurable).2 inferInstance
  have hHi (i : Fin d) : Integrable (fun b => H b i) μ :=
    ((hVright i).sub (hVleft i)).sub (integrable_const _)
  have hH : Integrable H μ := integrable_pi_iff.mpr hHi
  have hS : Ch04.annealedSigmaStarInv μ (cubeSet Q) =
      shellAnnealedInverseStar μ n • (1 : Mat d) := (shell_annealed_scalar_blocks hP hκ ν.1 ν.2 n).2.1
  have hK : (Ch04.annealedBlockMatrix μ (cubeSet Q)).lowerLeft = 0 := by
    have h := (shell_annealed_scalar_blocks hP hκ ν.1 ν.2 n).2.2
    exact neg_eq_zero.mp h
  rw [show ζ = H ∘ a from funext he]
  refine ⟨hH.comp_measurable haM, ?_⟩
  change (∫ ω, H (a ω) ∂P.toMeasure) = shellAnnealedInverseStar μ n • q - p
  rw [← integral_map haM.aemeasurable hH.aestronglyMeasurable]
  change (∫ b, H b ∂μ) = _
  ext i
  rw [eval_integral hHi]
  change (∫ b, (matVecMul (B b).lowerRight q i - matVecMul (B b).lowerLeft p i) - p i ∂μ) = _
  have hsplit :
      (∫ b, (matVecMul (B b).lowerRight q i - matVecMul (B b).lowerLeft p i) - p i ∂μ) =
      (∫ b, matVecMul (B b).lowerRight q i ∂μ) -
        (∫ b, matVecMul (B b).lowerLeft p i ∂μ) - p i := by
    calc
      _ = (∫ b, matVecMul (B b).lowerRight q i - matVecMul (B b).lowerLeft p i ∂μ) -
          (∫ _, p i ∂μ) := integral_sub ((hVright i).sub (hVleft i)) (integrable_const _)
      _ = _ := by
        rw [integral_sub (hVright i) (hVleft i), integral_const, probReal_univ, one_smul]
  rw [hsplit]
  have hI₁ : (∫ b, matVecMul (B b).lowerRight q i ∂μ) =
      matVecMul (Ch04.annealedSigmaStarInv μ (cubeSet Q)) q i := by
    change (∫ b, ∑ j : Fin d, (B b).lowerRight i j * q j ∂μ) =
      ∑ j : Fin d, Ch04.annealedSigmaStarInv μ (cubeSet Q) i j * q j
    rw [integral_finsetSum _ (fun j _ => (hright i j).mul_const (q j))]
    exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _
  have hI₂ : (∫ b, matVecMul (B b).lowerLeft p i ∂μ) =
      matVecMul (Ch04.annealedBlockMatrix μ (cubeSet Q)).lowerLeft p i := by
    change (∫ b, ∑ j : Fin d, (B b).lowerLeft i j * p j ∂μ) =
      ∑ j : Fin d, (Ch04.annealedBlockMatrix μ (cubeSet Q)).lowerLeft i j * p j
    rw [integral_finsetSum _ (fun j _ => (hleft i j).mul_const (p j))]
    exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _
  rw [hI₁, hI₂, hS, hK, smul_matVecMul]
  simp [matVecMul, Matrix.one_apply]

/-- Small initial mean defect makes the square of the mean gradient a
second-order term at every scale above the cutoff. -/
theorem finiteCutoff_mean_gradient_sq_le {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) {r n : ℤ} (hrn : r ≤ n) {c : ℝ}
    (hsmall : shellMeanDefect (shellSkewCoeffLaw P ν hκ) r ≤ c)
    (e : Vec d) (he : vecNormSq e = 1) :
    let a := fun ω => skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
    let ha := fun ω => skewRegCoeff_locallyUniformlyElliptic ν ν.2
      (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)
    let μ := shellSkewCoeffLaw P ν hκ
    let s := shellEffectiveConductivity μ
    let u := Real.sqrt s
    let ζ := fun ω => coarseScaleSeparation (a ω) (ha ω) (originCube d n) (u⁻¹ • e) (u • e)
    s * vecNormSq (∫ ω, ζ ω ∂P.toMeasure) ≤ 4 * c * shellMeanDefect μ n := by
  intro a ha μ s u ζ
  have hins := finiteCutoff_integral_mean_gradient hP hκ ν n (u⁻¹ • e) (u • e)
  have hs : 0 < s := (shell_effectiveConductivity_limit hP hκ ν.1 ν.2).1
  have hu : 0 < u := Real.sqrt_pos.mpr hs
  have hu2 : u ^ 2 = s := Real.sq_sqrt hs.le
  have hn : s * vecNormSq (∫ ω, ζ ω ∂P.toMeasure) = (s * shellAnnealedInverseStar μ n - 1) ^ 2 := by
    rw [hins.2, smul_smul, ← sub_smul, vecNormSq_smul, he, mul_one]
    rw [← hu2]
    field_simp [hu.ne']; ring
  rw [hn]
  have hsq := (shell_effectiveConductivity_limit hP hκ ν.1 ν.2).2.2 n
  have hpos := (shell_annealed_star_positive_and_le_B hP hκ ν.1 ν.2 n).1
  have hI : 1 ≤ s * shellAnnealedInverseStar μ n := by
    have hh := mul_le_mul_of_nonneg_right hsq.1 hpos.le
    change (shellAnnealedInverseStar μ n)⁻¹ * shellAnnealedInverseStar μ n ≤ _ at hh
    rwa [inv_mul_cancel₀ hpos.ne'] at hh
  have hJ : 2 * shellMeanDefect μ n = shellAnnealedB μ n / s + s * shellAnnealedInverseStar μ n - 2 := by
    unfold shellMeanDefect
    change 2 * ((_ + _ - 2) / 2) = _
    ring
  have hmono := shell_meanDefect_nonnegative_antitone hP hκ ν.1 ν.2
  have hc : shellMeanDefect μ n ≤ c := (hmono.2 hrn).trans hsmall
  have hBs : 1 ≤ shellAnnealedB μ n / s := (le_div_iff₀ hs).mpr (by simpa only [one_mul] using hsq.2)
  have h₂ : s * shellAnnealedInverseStar μ n - 1 ≤ 2 * shellMeanDefect μ n := by
    linarith only [hJ, hBs]
  calc
    _ ≤ (2 * shellMeanDefect μ n) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hI) h₂ _
    _ = (4 * shellMeanDefect μ n) * shellMeanDefect μ n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (hmono.1 n)

end SpontaneousStochasticity.Defect
