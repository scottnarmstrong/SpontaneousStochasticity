module

public import SpontaneousStochasticity.Grad.EffectiveConductivity
public import SpontaneousStochasticity.Grad.AnnealedResponse
public import SpontaneousStochasticity.Grad.AdjointField
import SpontaneousStochasticity.Grad.AnnealedAdjoint
import SpontaneousStochasticity.Grad.MeanDefectScalars

/-! # The expected response and the mean defect at the effective scalar -/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Homogenization.Book.Ch04 MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The expected response with the two reciprocal square-root loadings. -/
@[expose] noncomputable def shellExpectedResponseAt
    (μ : RestrictionCoeffLaw d) (n : ℤ) (t : ℝ) (e : Vec d) : ℝ :=
  expectedResponseJCubeSet μ (originCube d n) ((Real.sqrt t)⁻¹ • e) (Real.sqrt t • e)

/-- The mean defect evaluated at the effective scalar. The on-carrier
characterization identifies this scalar formula with the expected
response for every unit direction. -/
@[expose] noncomputable def shellMeanDefect (μ : RestrictionCoeffLaw d) (n : ℤ) : ℝ :=
  let s := shellEffectiveConductivity μ
  (shellAnnealedB μ n / s + s * shellAnnealedInverseStar μ n - 2) / 2

theorem shell_expectedResponseAt_scalar (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (n : ℤ) (t : ℝ) (ht : 0 < t) (e : Vec d) (he : vecNormSq e = 1) :
    let μ := shellSkewCoeffLaw P ν hκ
    2 * shellExpectedResponseAt μ n t e =
      shellAnnealedB μ n / t + t * shellAnnealedInverseStar μ n - 2 := by
  let μ := shellSkewCoeffLaw P ν hκ
  have he' : vecDot e e = 1 := by simpa only [vecDot, vecNormSq, pow_two] using he
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  change 2 * expectedResponseJCubeSet μ (originCube d n) _ _ = _
  rw [shell_expectedResponse_quadratic hP hκ ν hν, vecNormSq_smul, vecNormSq_smul,
    vecDot_smul_left, vecDot_smul_right, he, he', mul_one, mul_one, mul_one,
    inv_mul_cancel₀ hr.ne', inv_pow, Real.sq_sqrt ht.le]
  ring

theorem shell_meanDefect_eq_expectedResponse (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (n : ℤ) (e : Vec d) (he : vecNormSq e = 1) :
    let μ := shellSkewCoeffLaw P ν hκ
    shellMeanDefect μ n = shellExpectedResponseAt μ n (shellEffectiveConductivity μ) e := by
  let μ := shellSkewCoeffLaw P ν hκ
  have hs := (shell_effectiveConductivity_limit hP hκ ν hν).1
  have h := shell_expectedResponseAt_scalar hP hκ ν hν n (shellEffectiveConductivity μ) hs e he
  change (_ : ℝ) / 2 = _
  linarith only [h]

theorem shell_meanDefect_identity (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (n : ℤ) (t : ℝ) (ht : 0 < t) (e : Vec d) (he : vecNormSq e = 1) :
    let μ := shellSkewCoeffLaw P ν hκ
    let s := shellEffectiveConductivity μ
    2 * shellExpectedResponseAt μ n t e =
      (shellAnnealedB μ n - s) / t + t * (1 / shellAnnealedStar μ n - 1 / s) +
        (s - t)^2 / (t * s) := by
  let μ := shellSkewCoeffLaw P ν hκ
  have hs := (shell_effectiveConductivity_limit hP hκ ν hν).1
  have h := shell_expectedResponseAt_scalar hP hκ ν hν n t ht e he
  change _ = _ + t * (1 / shellAnnealedStar μ n - _) + _
  rw [one_div, shellAnnealedStar, inv_inv]
  exact h.trans (meanResponse_scalar_decomposition hs ht)

theorem shell_meanDefect_small_response (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (n : ℤ) (t : ℝ) (ht : 0 < t) (e : Vec d) (he : vecNormSq e = 1)
    (hsmall : 2 * shellExpectedResponseAt (shellSkewCoeffLaw P ν hκ) n t e ≤ 1 / 2) :
    let μ := shellSkewCoeffLaw P ν hκ
    t / 2 ≤ shellEffectiveConductivity μ ∧ shellEffectiveConductivity μ ≤ 2 * t ∧
      shellMeanDefect μ n ≤ 2 * shellExpectedResponseAt μ n t e := by
  let μ := shellSkewCoeffLaw P ν hκ
  obtain ⟨hs, _, hsq⟩ := shell_effectiveConductivity_limit hP hκ ν hν
  have hr := (shell_annealed_star_positive_and_le_B hP hκ ν hν n).1
  have hsr : 1 / shellEffectiveConductivity μ ≤ shellAnnealedInverseStar μ n := by
    have hh := inv_anti₀ (inv_pos.mpr hr : 0 < shellAnnealedStar μ n) (hsq n).1
    simpa only [one_div, shellAnnealedStar, inv_inv] using hh
  have h := shell_expectedResponseAt_scalar hP hκ ν hν n t ht e he
  rw [h] at hsmall
  dsimp only
  rw [h]
  exact meanResponse_small_scalar hs ht (hsq n).2 hsr hsmall

/-- Lemma 4.2: the mean defect is nonnegative and nonincreasing in the scale of the cube. -/
theorem shell_meanDefect_nonnegative_antitone (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) :
    let μ := shellSkewCoeffLaw P ν hκ
    (∀ n, 0 ≤ shellMeanDefect μ n) ∧ Antitone (shellMeanDefect μ) := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  let : NeZero d := ⟨by omega⟩
  let μ := shellSkewCoeffLaw P ν hκ
  let e : Vec d := Pi.single 0 1
  have he : vecNormSq e = 1 := by simp [vecNormSq, e, vecDot_single_left]
  have h (n : ℤ) := shell_meanDefect_eq_expectedResponse hP hκ ν hν n e he
  refine ⟨fun n => ?_, fun n m hnm => ?_⟩
  · rw [h n]
    apply integral_nonneg
    intro a
    exact responseJ_nonneg _ _ _ a
  · rw [h m, h n]
    exact shell_expectedResponse_antitone hP hκ ν hν _ _ hnm

/-- Lemma 4.2: the mean of the other mixed block vanishes. -/
theorem shell_annealed_upper_mixed_eq_zero (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (n : ℤ) :
    (annealedBlockMatrixAtScale (shellSkewCoeffLaw P ν hκ) n).upperRight = 0 := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  let : NeZero d := ⟨by omega⟩
  let μ := shellSkewCoeffLaw P ν hκ
  let Q := originCube d n
  have hC := shellSkewCoeffLaw_carrier ν hν hκ
  have hK := (shell_annealed_scalar_blocks hP hκ ν hν n).2.2
  have hL : (annealedBlockMatrix μ (cubeSet Q)).lowerLeft = 0 := by
    have hh := congrArg Neg.neg hK
    simpa only [annealedSigmaStarInvKappaMeanAtScale, annealedSigmaStarInvKappaMean, neg_neg, neg_zero] using hh
  ext i j
  change (annealedBlockMatrix μ (cubeSet Q)).upperRight i j = _
  rw [annealedBlockMatrix_upperRight_apply]
  calc
    _ = ∫ a : RegCoeffField d, (coarseBlockMatrix (cubeSet Q) a.toFun).lowerLeft j i ∂μ := by
      apply integral_congr_ae
      filter_upwards [hC.ae_locallyUniformlyEllipticField] with a ha
      rw [RestrictionLawCarrier.coarseBlockMatrix_cubeSet_eq_ch02_coarseBlockMatrix_of_aelocallyUniformlyEllipticField ha]
      exact Homogenization.Book.Ch02.isSymmetricBlockMat_coarseBlockMatrix _ _ (Sum.inl i) (Sum.inr j)
    _ = _ := by rw [← annealedBlockMatrix_lowerLeft_apply, hL]; simp

/-- Lemma 4.2: the mean defect does not change under translations of the cube. -/
theorem shell_meanDefect_translated (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (n : ℤ) (z e : Vec d) (he : vecNormSq e = 1) :
    let μ := shellSkewCoeffLaw P ν hκ
    let s := shellEffectiveConductivity μ
    (∫ a : RegCoeffField d, ResponseJ (translateSet z (cubeSet (originCube d n)))
      ((Real.sqrt s)⁻¹ • e) (Real.sqrt s • e) a.toFun ∂μ) = shellMeanDefect μ n :=
  (shell_expectedResponse_translated_cube hP hκ ν hν (originCube d n) z _ _).trans
    (shell_meanDefect_eq_expectedResponse hP hκ ν hν n e he).symm

/-- Lemma 4.2: the mean defect does not change under transposition. -/
theorem shell_meanDefect_adjoint (ν : ℝ)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (n : ℤ) :
    shellEffectiveConductivity (shellSkewCoeffLaw P ν (stationarySkewField_neg hκ)) =
      shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) ∧
    shellMeanDefect (shellSkewCoeffLaw P ν (stationarySkewField_neg hκ)) n =
      shellMeanDefect (shellSkewCoeffLaw P ν hκ) n := by
  rw [shellSkewCoeffLaw_neg_eq ν hκ]
  exact ⟨rfl, rfl⟩

end SpontaneousStochasticity.Grad
