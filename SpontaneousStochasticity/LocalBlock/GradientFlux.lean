module

public import Homogenization.Sobolev.L2Ambient
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.LocalComparisonBridges
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # An L² bound for the flux of a coefficient difference -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02 Homogenization.CubeCalderonZygmund

/-- An almost-everywhere bound for the matrix operator norm controls its
action on the Hilbert-vector L² class of a gradient. -/
theorem localBlock_gradientFlux_l2_le {d : ℕ} {Q : Set (Vec d)}
    {A : CoeffField d} {g : Vec d → Vec d} (hg : MemVectorL2 Q g)
    (hF : MemVectorL2 Q (fun x => matVecMul (A x) (g x))) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ᵐ x ∂volume.restrict Q, matrixOperatorNorm (A x) ≤ M) :
    ‖toHilbertVectorL2OfVecField hF‖ ≤ M * ‖toHilbertVectorL2OfVecField hg‖ := by
  let f := hilbertifyVecField (fun x => matVecMul (A x) (g x))
  let v := hilbertifyVecField g
  have hf : MemLp f 2 (volume.restrict Q) := memHilbertVectorL2_hilbertifyVecField hF
  have hv : MemLp v 2 (volume.restrict Q) := memHilbertVectorL2_hilbertifyVecField hg
  have hpt : ∀ᵐ x ∂volume.restrict Q, ‖f x‖ ≤ ‖(M • v) x‖ := by
    filter_upwards [hA] with x hx
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
    change ‖HilbertVec.ofVec (matVecMul (A x) (g x))‖ ≤ M * ‖HilbertVec.ofVec (g x)‖
    change vecNorm (matVecMul (A x) (g x)) ≤ M * vecNorm (g x)
    exact (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (A x) (g x)).trans
      (mul_le_mul_of_nonneg_right hx (vecNorm_nonneg _))
  have h := eLpNorm_mono_ae (p := 2) hf.aestronglyMeasurable hpt
  rw [norm_toHilbertVectorL2OfVecField_eq_eLpNorm_toReal,
    norm_toHilbertVectorL2OfVecField_eq_eLpNorm_toReal]
  have he := ENNReal.toReal_mono (hv.const_smul M).eLpNorm_ne_top h
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs, abs_of_nonneg hM] at he
  exact he

end SpontaneousStochasticity.LocalBlock
