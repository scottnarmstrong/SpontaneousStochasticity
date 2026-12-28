module

public import SpontaneousStochasticity.Cellpair.AnchoredCoefficient
public import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
public import SpontaneousStochasticity.Statements.Defs.DirichletTrial
public import Homogenization.Book.Ch02.Block
import SpontaneousStochasticity.Cellpair.ViscousDensity
import SpontaneousStochasticity.Fractional.BesselNorm
import SpontaneousStochasticity.Viscous.Data.Series
import Homogenization.Ambient.CoefficientFieldHilbert

/-! # The unhalved doubled density reads out the trial energy -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory TopologicalSpace
open scoped ENNReal

/-- The unnormalized energy is the integral of the doubled
quadratic density for the forward anchored stream. The potential is allowed
arbitrary boundary trace. -/
theorem currentEnergy_eq_cellpair_lintegral {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    (U : Domain d) (ν : {v : ℝ // 0 < v})
    (v : H1Function (U : Set (Vec d)))
    (j : CurrentWithDivergence (⟨U, U.isOpen⟩ : Opens (Vec d))) :
    currentEnergy hgamma k ν v j =
      ∫⁻ x in (U : Set (Vec d)), ENNReal.ofReal
        (blockVecDot (v.grad x, fun i => j.1.1 x i)
          (blockMatVecMul (blockMatrixField (anchoredCellCoeff hgamma k U ν false) x)
            (v.grad x, fun i => j.1.1 x i))) := by
  let μ := volumeMeasureOn (U : Set (Vec d))
  let p := fun x => HilbertVec.ofVec (v.grad x)
  let r := currentResidual hgamma k v j
  have hp : AEStronglyMeasurable p μ :=
    (HilbertVec.ofVecL d).continuous.comp_aestronglyMeasurable v.grad_memVectorL2.aestronglyMeasurable
  have hkgrad : AEStronglyMeasurable
      (fun x => matVecMul (anchoredStream hgamma k x) (v.grad x)) μ := by
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_pi_iff.mpr
    intro i
    change AEMeasurable
      (fun x => ∑ l : Fin d, anchoredStream hgamma k x i l * v.grad x l) μ
    have heq : (∑ l : Fin d, fun x => anchoredStream hgamma k x i l * v.grad x l) =
        (fun x => ∑ l : Fin d, anchoredStream hgamma k x i l * v.grad x l) := by
      funext x
      exact Finset.sum_apply x _ _
    rw [← heq]
    exact Finset.aemeasurable_sum Finset.univ (f := fun l x =>
      anchoredStream hgamma k x i l * v.grad x l) (fun l _ =>
      ((Viscous.anchoredStream_continuous hgamma k).matrix_elem i l).measurable.aemeasurable.mul
        (v.gradMemL2 l).aestronglyMeasurable.aemeasurable)
  have hr : AEStronglyMeasurable r μ :=
    (Lp.aestronglyMeasurable j.1.1).sub
      ((HilbertVec.ofVecL d).continuous.comp_aestronglyMeasurable hkgrad)
  have he (x : Vec d) :
      blockVecDot (v.grad x, fun i => j.1.1 x i)
        (blockMatVecMul (blockMatrixField (anchoredCellCoeff hgamma k U ν false) x)
          (v.grad x, fun i => j.1.1 x i)) =
        ν.1 * ‖p x‖ ^ 2 + ν.1⁻¹ * ‖r x‖ ^ 2 := by
    change blockVecDot (v.grad x, fun i => j.1.1 x i) (blockMatVecMul
      (blockMatrixOfCoeff ((anchoredCellCoeff hgamma k U ν false).toCoeffField x))
      (v.grad x, fun i => j.1.1 x i)) = _
    simp only [anchoredCellCoeff_apply, Bool.false_eq_true, ite_false]
    rw [cellpair_viscous_quadratic ν.2 (Viscous.anchoredStream_skew hgamma k x),
      HilbertVec.norm_sq_ofVec, HilbertVec.norm_sq_eq_vecDot]
    rfl
  change ENNReal.ofReal ν.1 * eLpNorm p 2 μ ^ 2 +
    (ENNReal.ofReal ν.1)⁻¹ * eLpNorm r 2 μ ^ 2 = _
  rw [← Fractional.lintegral_enorm_sq_eq_eLpNorm_sq μ p hp,
    ← Fractional.lintegral_enorm_sq_eq_eLpNorm_sq μ r hr,
    ← lintegral_const_mul'' _ (hp.enorm.pow_const 2),
    ← lintegral_const_mul'' _ (hr.enorm.pow_const 2),
    ← lintegral_add_left' ((hp.enorm.pow_const 2).const_mul _)]
  apply lintegral_congr
  intro x
  rw [he, ENNReal.ofReal_add (mul_nonneg ν.2.le (sq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr ν.2.le) (sq_nonneg _)),
    ENNReal.ofReal_mul ν.2.le, ENNReal.ofReal_mul (inv_nonneg.mpr ν.2.le),
    ENNReal.ofReal_inv_of_pos ν.2]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The same readout for the explicitly zero-trace trial carrier. -/
theorem dirichletTrialEnergy_eq_cellpair_lintegral {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    (U : Domain d) (ν : {v : ℝ // 0 < v})
    (trial : DirichletTrial (⟨U, U.isOpen⟩ : Opens (Vec d))) :
    currentEnergy hgamma k ν trial.1.toH1Function trial.2 =
      ∫⁻ x in (U : Set (Vec d)), ENNReal.ofReal
        (blockVecDot (trial.1.toH1Function.grad x, fun i => trial.2.1.1 x i)
          (blockMatVecMul (blockMatrixField (anchoredCellCoeff hgamma k U ν false) x)
            (trial.1.toH1Function.grad x, fun i => trial.2.1.1 x i))) :=
  currentEnergy_eq_cellpair_lintegral hgamma k U ν trial.1.toH1Function trial.2

end SpontaneousStochasticity.Cellpair
