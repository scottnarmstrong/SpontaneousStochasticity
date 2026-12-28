module

public import SpontaneousStochasticity.Grad.AnnealedScalars
import SpontaneousStochasticity.Grad.AnnealedResponse
import SpontaneousStochasticity.Grad.AnnealedIntegrability
import SpontaneousStochasticity.Grad.SkewCoefficientSymmetry
import Mathlib.Topology.Order.MonotoneConvergence

/-! # The limit of the annealed inverse-star scalars -/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Homogenization.Book Homogenization.Book.Ch04 MeasureTheory Filter Set
open scoped Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The reciprocal of the scalar annealed inverse-star block. -/
@[expose] noncomputable def shellAnnealedStar (μ : RestrictionCoeffLaw d) (n : ℤ) : ℝ :=
  (shellAnnealedInverseStar μ n)⁻¹

/-- The effective scalar for a stationary skew coefficient, characterized
by the limit of the annealed starred scalar on its law carrier. -/
@[expose] noncomputable def shellEffectiveConductivity (μ : RestrictionCoeffLaw d) : ℝ :=
  ⨆ n : ℤ, shellAnnealedStar μ n

/-- Lemma 4.2: the two scalars of the mean matrix are monotone in the scale of the cube. -/
theorem shell_annealed_scales_antitone (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) :
    let μ := shellSkewCoeffLaw P ν hκ
    Antitone (shellAnnealedB μ) ∧ Antitone (shellAnnealedInverseStar μ) := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  let : NeZero d := ⟨by omega⟩
  let e : Vec d := Pi.single 0 1
  have he : vecNormSq e = 1 := by simp [vecNormSq, e, vecDot_single_left]
  have hB (n : ℤ) := shell_expectedResponse_quadratic hP hκ ν hν n e 0
  have hS (n : ℤ) := shell_expectedResponse_quadratic hP hκ ν hν n 0 e
  have hBm := shell_expectedResponse_antitone hP hκ ν hν e 0
  have hSm := shell_expectedResponse_antitone hP hκ ν hν 0 e
  have hzero : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot_zero_left]
  simp only [he, hzero, vecDot_zero_right, vecDot_zero_left, mul_one, mul_zero,
    add_zero, zero_add, sub_zero] at hB hS
  refine ⟨fun n m hnm => ?_, fun n m hnm => ?_⟩
  · rw [← hB n, ← hB m]
    exact mul_le_mul_of_nonneg_left (hBm hnm) zero_le_two
  · rw [← hS n, ← hS m]
    exact mul_le_mul_of_nonneg_left (hSm hnm) zero_le_two

theorem shell_annealed_star_positive_and_le_B (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (n : ℤ) :
    let μ := shellSkewCoeffLaw P ν hκ
    0 < shellAnnealedInverseStar μ n ∧ shellAnnealedStar μ n ≤ shellAnnealedB μ n := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  let : NeZero d := ⟨by omega⟩
  let μ := shellSkewCoeffLaw P ν hκ
  have hC := shellSkewCoeffLaw_carrier ν hν hκ
  have h := Internal.annealedPrimitiveScalarizationData_of_isotropic_adjoint hC
    (shellSkewCoeffLaw_isotropic ν hκ) (shellSkewCoeffLaw_adjoint ν hκ) n
  have hi := integrable_shell_coarseBlocks hP hκ ν hν (originCube d n)
  have he := shell_annealed_scalar_blocks hP hκ ν hν n
  have hb : h.barB = shellAnnealedB μ n := by
    have hh := congrArg (fun M : Mat d => M 0 0) (h.b_eq.symm.trans he.1)
    simpa using hh
  have hs : h.barSigmaStarInv = shellAnnealedInverseStar μ n := by
    have hh := congrArg (fun M : Mat d => M 0 0) (h.sigmaStarInv_eq.symm.trans he.2.1)
    simpa using hh
  have hs₀ := RestrictionLawCarrier.Internal.barSigmaStarInv_pos_of_integrable_coarseFullBlockMatrixAtCube hC h hi
  have hbs := RestrictionLawCarrier.Internal.one_le_primitive_contrast_of_integrable_coarseFullBlockMatrixAtCube hC h hi
  change 1 ≤ h.barB * h.barSigmaStarInv at hbs
  rw [hb, hs] at hbs
  rw [hs] at hs₀
  refine ⟨hs₀, ?_⟩
  change (shellAnnealedInverseStar μ n)⁻¹ ≤ shellAnnealedB μ n
  rw [← one_div]
  exact (div_le_iff₀ hs₀).2 hbs

/-- Lemma 4.2: the dual scalar increases to the effective conductivity. -/
theorem shell_effectiveConductivity_limit (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) :
    let μ := shellSkewCoeffLaw P ν hκ
    0 < shellEffectiveConductivity μ ∧
      Tendsto (shellAnnealedStar μ) atTop (𝓝 (shellEffectiveConductivity μ)) ∧
      ∀ n : ℤ, shellAnnealedStar μ n ≤ shellEffectiveConductivity μ ∧
        shellEffectiveConductivity μ ≤ shellAnnealedB μ n := by
  let μ := shellSkewCoeffLaw P ν hκ
  have hpos (n : ℤ) := (shell_annealed_star_positive_and_le_B hP hκ ν hν n).1
  have hle (n : ℤ) := (shell_annealed_star_positive_and_le_B hP hκ ν hν n).2
  obtain ⟨hB, hS⟩ := shell_annealed_scales_antitone hP hκ ν hν
  have hm : Monotone (shellAnnealedStar μ) := by
    intro n m hnm
    exact inv_anti₀ (hpos m) (hS hnm)
  have hb (n : ℤ) : ∀ m : ℤ, shellAnnealedStar μ m ≤ shellAnnealedB μ n := by
    intro m
    by_cases h : m ≤ n
    · exact (hm h).trans (hle n)
    · exact (hle m).trans (hB (le_of_not_ge h))
  have hbd : BddAbove (range (shellAnnealedStar μ)) := ⟨shellAnnealedB μ 0, by rintro x ⟨m, rfl⟩; exact hb 0 m⟩
  have h₀ : 0 < shellAnnealedStar μ 0 := inv_pos.mpr (hpos 0)
  refine ⟨h₀.trans_le (le_ciSup hbd 0), tendsto_atTop_ciSup hm hbd, fun n => ?_⟩
  exact ⟨le_ciSup hbd n, ciSup_le (hb n)⟩

end SpontaneousStochasticity.Grad
