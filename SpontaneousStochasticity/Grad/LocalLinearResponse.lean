module

public import SpontaneousStochasticity.Grad.SkewCoefficientLaw
public import Homogenization.PDE.Harmonic
public import Homogenization.Book.Ch04.Theorems.Expectations
import Homogenization.Book.Ch02.Theorems.CoarseGrainingEstimates
import Homogenization.Internal.Ch02.Adapters
import Algsuperdiff.Section3.Provider.Base.CGBoundSpecialization

/-! # The linear response estimate on the actual local harmonic function -/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Homogenization.Book MeasureTheory

variable {d : ℕ}

private theorem skewCoeff_energy_quadratic (ν : ℝ) (K : Mat d) (hK : K.transpose = -K)
    (p : Vec d) : vecDot p (matVecMul (symmPart (ν • (1 : Mat d) + K)) p) =
      ν * vecNormSq p := by
  have he : symmPart (ν • (1 : Mat d) + K) = ν • (1 : Mat d) := by
    rw [symmPart_eq_smul_add_transpose]
    change (1 / 2 : ℝ) • ((ν • (1 : Mat d) + K) + (ν • (1 : Mat d) + K).transpose) = _
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hK]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [he, Algsuperdiff.Section3.Provider.Base.vecDot_matVecMul_smul_one]

/-- The linear response bound for an actual harmonic gradient, with
energy density reduced to viscosity times its squared Euclidean norm. -/
theorem skewCoeff_local_linear_response [NeZero d] (ν : ℝ) (hν : 0 < ν)
    (k : C(Vec d, Mat d)) (hk : ∀ x, (k x).transpose = -k x)
    (Q : TriadicCube d) (g : Vec d → Vec d)
    (hg : IsAHarmonicGradient (skewRegCoeff ν k).toFun (openCubeSet Q) g) (p q : Vec d) :
    |volumeAverage (openCubeSet Q) (fun x =>
      vecDot p (matVecMul (ν • (1 : Mat d) + k x) (g x)) - vecDot q (g x))| ≤
      Real.sqrt (volumeAverage (openCubeSet Q) (fun x => ν * vecNormSq (g x))) *
        Real.sqrt (2 * Ch04.restrictionResponseJObservableCubeSet Q p q (skewRegCoeff ν k)) := by
  let a := skewRegCoeff ν k
  let ha := skewRegCoeff_locallyUniformlyElliptic ν hν k hk
  let U := Ch02.cubeDomain Q
  let aQ := (Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField a ha).coeffOn Q
  obtain ⟨⟨w, hw⟩, hsol⟩ := hg
  have hwH : IsAHarmonicGradient aQ.toCoeffField (U : Set (Vec d)) w.grad := by
    exact ⟨⟨w, rfl⟩, hw.symm ▸ hsol⟩
  let u : Ch02.Solution U aQ := ⟨w, hwH⟩
  have h := (Ch02.responseCoarseGrainingEstimatesTheory U aQ).linear_response p q u
  have hJ : Ch02.responseJ U aQ p q = Ch04.restrictionResponseJObservableCubeSet Q p q a := by
    rw [Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ]
    change ResponseJ (openCubeSet Q) p q a.toFun = ResponseJ (cubeSet Q) p q a.toFun
    exact (responseJ_cubeSet_eq_openCubeSet_of_triadicCube Q p q a.toFun).symm
  rw [hJ] at h
  change |volumeAverage (openCubeSet Q) (fun x => vecDot p (matVecMul (a x) (w.grad x)) -
    vecDot q (w.grad x))| ≤ Real.sqrt (volumeAverage (openCubeSet Q)
      (fun x => vecDot (w.grad x) (matVecMul (symmPart (a x)) (w.grad x)))) *
      Real.sqrt (2 * Ch04.restrictionResponseJObservableCubeSet Q p q a) at h
  rw [hw] at h
  simpa only [a, skewRegCoeff, skewCoeff_energy_quadratic ν (k _) (hk _)] using h

end SpontaneousStochasticity.Grad
