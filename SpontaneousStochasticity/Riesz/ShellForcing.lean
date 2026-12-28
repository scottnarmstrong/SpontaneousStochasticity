module

public import SpontaneousStochasticity.Riesz.MatrixMultiplier
public import SpontaneousStochasticity.Riesz.PotentialDilation
public import Algsuperdiff.Probability.StationaryValueProjection

/-! # Scaling the shell forcing

The observation at the origin reuses ABK's forcing on the regular-field
carrier. The shell-zero Gaussian tail supplies its square integrability,
which dilation transports to every shell.
-/

public section

namespace SpontaneousStochasticity.Riesz

open Homogenization MeasureTheory Algsuperdiff.Frozen.Assumptions
open scoped ENNReal BigOperators

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem originForcing_dilate_zero (k : ℤ) (e : Vec d) (j : ShellSequence d) :
    ShellField.originForcing e (ShellField.forgetShell (j k)) =
      (3 : ℝ) ^ (gamma * (k : ℝ)) •
        ShellField.originForcing e (ShellField.forgetShell (Shell.dilate gamma k j 0)) := by
  have hd := Shell.dilate_apply gamma k j 0 0
  simp only [zero_add, smul_zero, neg_mul] at hd
  change HilbertVec.ofVecL d (matVecMul (j k 0) e) =
    (3 : ℝ) ^ (gamma * (k : ℝ)) •
      HilbertVec.ofVecL d (matVecMul (Shell.dilate gamma k j 0 0) e)
  rw [hd, smul_matVecMul, map_smul, smul_smul,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
    mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne', one_smul]

private theorem memLp_shellForcing (hP : ShellLaw d gamma cstar P)
    (k : ℤ) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    MemLp (fun j : ShellSequence d => ShellField.originForcing e (ShellField.forgetShell (j k)))
      2 P.toMeasure := by
  have hj2 : ShellLawJ2 d P := by obtain ⟨_, _, h, _, _, _⟩ := hP; exact h
  have h0 := (ShellField.memLp_originForcing_of_j2_tail P hj2.gaussian_tail e he).comp_measurePreserving
    (show MeasurePreserving (ShellField.forgetShell ∘ fun j : ShellSequence d => j 0)
      P.toMeasure (ShellField.zeroShellRegLaw P).toMeasure from
        ⟨ShellField.measurable_zeroShellRegMap, rfl⟩)
  have hk := MemLp.const_smul
    (h0.comp_measurePreserving (Shell.measurePreserving_dilate hP k))
    ((3 : ℝ) ^ (gamma * (k : ℝ)))
  exact MemLp.ae_eq (ae_of_all _ fun j => (originForcing_dilate_zero (gamma := gamma) k e j).symm) hk

private theorem memLp_shellForcingCoordinate (hP : ShellLaw d gamma cstar P)
    (k : ℤ) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) (i : Fin d) :
    MemLp (fun j : ShellSequence d =>
      (ShellField.originForcing e (ShellField.forgetShell (j k)) i : ℂ)) 2 P.toMeasure := by
  let L : HilbertVec d →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  have hi := (Complex.ofRealCLM.comp L).comp_memLp' (memLp_shellForcing hP k e he)
  exact hi

/-- The real vector forcing at the origin on the canonical sequence law. -/
noncomputable def shellForcingL2 (hP : ShellLaw d gamma cstar P)
    (k : ℤ) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) : Lp (HilbertVec d) 2 P.toMeasure :=
  (memLp_shellForcing hP k e he).toLp
    (fun j => ShellField.originForcing e (ShellField.forgetShell (j k)))

/-- The real forcing class represents the shell's matrix-vector product. -/
theorem ae_shellForcingL2 (hP : ShellLaw d gamma cstar P)
    (k : ℤ) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    (shellForcingL2 hP k e he : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      fun j => ShellField.originForcing e (ShellField.forgetShell (j k)) :=
  (memLp_shellForcing hP k e he).coeFn_toLp

/-- The real shell forcing dilates with amplitude `3 ^ (gamma * k)`. -/
theorem shellForcingL2_dilation (hP : ShellLaw d gamma cstar P)
    (k : ℤ) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    shellForcingL2 hP k e he = (3 : ℝ) ^ (gamma * (k : ℝ)) •
      shellPotentialDilation hP k (shellForcingL2 hP 0 e he) := by
  apply Lp.ext
  filter_upwards [ae_shellForcingL2 hP k e he,
    Lp.coeFn_smul ((3 : ℝ) ^ (gamma * (k : ℝ))) (shellPotentialDilation hP k (shellForcingL2 hP 0 e he)),
    ae_shellPotentialDilation hP k (shellForcingL2 hP 0 e he),
    (Shell.measurePreserving_dilate hP k).quasiMeasurePreserving.ae_eq_comp
      (ae_shellForcingL2 hP 0 e he)] with j h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply, h₃, Function.comp_apply,
    show shellForcingL2 hP 0 e he (Shell.dilate gamma k j) = _ from h₄]
  exact originForcing_dilate_zero (gamma := gamma) k e j

/-- The squared norm of the real stationary projection of the shell forcing
scales by the prescribed factor `3 ^ (2 * gamma * k)`. -/
theorem shellPotentialProjection_shellForcing_norm_sq (hP : ShellLaw d gamma cstar P)
    (k : ℤ) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    let Q := (Grad.shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
    ‖Q (shellForcingL2 hP k e he)‖ ^ 2 =
      (3 : ℝ) ^ (2 * gamma * (k : ℝ)) * ‖Q (shellForcingL2 hP 0 e he)‖ ^ 2 := by
  dsimp only
  rw [shellForcingL2_dilation hP k e he, map_smul, shellPotentialProjection_dilation, norm_smul,
    LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _), mul_pow]
  congr 1
  rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

/-- The complex coordinates of the shell forcing at the origin. -/
noncomputable def shellForcingCoordinates (hP : ShellLaw d gamma cstar P)
    (k : ℤ) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    Fin d → Lp ℂ 2 P.toMeasure := fun i =>
  (memLp_shellForcingCoordinate hP k e he i).toLp
    (fun j => (ShellField.originForcing e (ShellField.forgetShell (j k)) i : ℂ))

/-- The scalar coordinates represent the literal matrix-vector forcing. -/
theorem ae_shellForcingCoordinates (hP : ShellLaw d gamma cstar P)
    (k : ℤ) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) (i : Fin d) :
    (shellForcingCoordinates hP k e he i : ShellSequence d → ℂ) =ᵐ[P.toMeasure]
      fun j => (ShellField.originForcing e (ShellField.forgetShell (j k)) i : ℂ) :=
  (memLp_shellForcingCoordinate hP k e he i).coeFn_toLp

end SpontaneousStochasticity.Riesz
