module

public import SpontaneousStochasticity.Cellpair.SubcellAverage
public import SpontaneousStochasticity.Cellpair.AnchoredCoefficient
public import SpontaneousStochasticity.Cellpair.Projection
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationBasicSplit

/-! # Squared gradient averages summed over a generation of cells -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open scoped ENNReal

/-- Summing the pure-current tests over a generation bounds the squared
unnormalized norm of the projected gradient by the common cost bound times
the unnormalized energy. -/
theorem integral_cellpair_projection_grad_sq_le {d : ℕ} [NeZero d] {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (n : ℕ) (ν : {v : ℝ // 0 < v}) (reverse : Bool)
    (v : H1Function (openCubeSet Q)) {j : Vec d → Vec d}
    (hj : MemVectorL2 (openCubeSet Q) j) (hj0 : IsSolenoidalOn (openCubeSet Q) j)
    {B : ℝ}
    (hB : ∀ R ∈ descendantsAtDepth Q n,
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
        (anchoredCellCoeff hgamma k (cubeDomain R) ν reverse)) ≤ B) :
    let X : DoubledField d := ⟨v.grad, j⟩
    (∫ x in openCubeSet Q, ‖HilbertVec.ofVec (cubeProjectionVec Q n v.grad x)‖ ^ 2) ≤
      B * ∫ x in openCubeSet Q, doubledBlockPairingIntegrand (cubeDomain Q)
        (anchoredCellCoeff hgamma k (cubeDomain Q) ν reverse) X X x := by
  let X : DoubledField d := ⟨v.grad, j⟩
  let a (R : Homogenization.TriadicCube d) := anchoredCellCoeff hgamma k (cubeDomain R) ν reverse
  let e (R : Homogenization.TriadicCube d) :=
    doubledBlockPairingIntegrand (cubeDomain R) (a R) X X
  let S := descendantsAtDepth Q n
  let p (x : Vec d) := ‖HilbertVec.ofVec (cubeProjectionVec Q n v.grad x)‖ ^ 2
  change (∫ x in openCubeSet Q, p x) ≤ B * ∫ x in openCubeSet Q, e Q x
  have hdis : (S : Set (Homogenization.TriadicCube d)).PairwiseDisjoint openCubeSet :=
    fun R hR T hT hn => (pairwiseDisjoint_descendantsAtDepth Q n hR hT hn).mono
      (openCubeSet_subset_cubeSet R) (openCubeSet_subset_cubeSet T)
  have he (R : Homogenization.TriadicCube d) : e R = e Q := by
    funext x
    have hcoeff : (a R).toCoeffField x = (a Q).toCoeffField x := by
      simp only [a, anchoredCellCoeff_apply]
    change blockVecDot (X.eval x)
      (blockMatVecMul (blockMatrixOfCoeff ((a R).toCoeffField x)) (X.eval x)) = _
    rw [hcoeff]
    rfl
  have hmem {R : Homogenization.TriadicCube d} (hR : R ∈ S) :
      MemVectorL2 (openCubeSet R) v.grad ∧ MemVectorL2 (openCubeSet R) j := by
    have hle := Measure.restrict_mono (openCubeSet_subset_of_mem_descendantsAtDepth hR)
      (le_refl (volume : Measure (Vec d)))
    exact ⟨v.grad_memVectorL2.mono_measure hle, hj.mono_measure hle⟩
  have hI {R : Homogenization.TriadicCube d} (hR : R ∈ S) :
      IntegrableOn (e Q) (openCubeSet R) volume := by
    rw [← he R]
    have h := hmem hR
    exact integrableOn_doubledBlockPairingIntegrand (a R) h.1 h.2 h.1 h.2
  have ha (R : Homogenization.TriadicCube d) :
      averageVec (cubeDomain R) v.grad = cubeAverageVec R v.grad := by
    funext i
    change (volume (openCubeSet R)).toReal⁻¹ * (∫ x in openCubeSet R, v.grad x i) =
      (cubeVolume R)⁻¹ * (∫ x in cubeSet R, v.grad x i)
    rw [volume_openCubeSet_toReal, setIntegral_cubeSet_eq_setIntegral_openCubeSet]
  have hp0 (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      Set.EqOn p (fun _ => ‖HilbertVec.ofVec (averageVec (cubeDomain R) v.grad)‖ ^ 2)
        (openCubeSet R) := by
    intro x hx
    dsimp only [p]
    rw [cubeProjectionVec_eq_cubeAverageVec_of_mem_descendantsAtDepth _ hR
      (openCubeSet_subset_cubeSet R hx), ha R]
  have hp (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      IntegrableOn p (openCubeSet R) volume := by
    let : Fact (volume (openCubeSet R) < ⊤) := ⟨volume_openCubeSet_lt_top R⟩
    have hi : IntegrableOn (fun _ => ‖HilbertVec.ofVec (averageVec (cubeDomain R) v.grad)‖ ^ 2)
        (openCubeSet R) volume := integrable_const _
    exact hi.congr_fun (hp0 R hR).symm (measurableSet_openCubeSet R)
  have hcell (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      (∫ x in openCubeSet R, p x) ≤ B * ∫ x in openCubeSet R, e Q x := by
    have h := sq_cellpair_gradient_average_on_descendant hR (a R) v hj hj0
    have hpos : 0 ≤ ∫ x in openCubeSet R, e R x := by
      apply integral_nonneg_of_ae
      exact (a R).aeElliptic.mono fun x hx =>
        blockMatrixOfCoeff_quadratic_nonneg hx (X.eval x)
    have hvol : 0 < (volume (openCubeSet R)).toReal := by
      rw [volume_openCubeSet_toReal]
      exact cubeVolume_pos R
    rw [setIntegral_congr_fun (measurableSet_openCubeSet R) (hp0 R hR),
      integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, ← he R]
    refine (mul_le_mul_of_nonneg_left h hvol.le).trans ?_
    change (volume (openCubeSet R)).toReal *
        (matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R) (a R)) *
          ((volume (openCubeSet R)).toReal⁻¹ * ∫ x in openCubeSet R, e R x)) ≤ _
    rw [mul_left_comm (volume (openCubeSet R)).toReal (matrixNorm _),
      ← mul_assoc (volume (openCubeSet R)).toReal, mul_inv_cancel₀ hvol.ne', one_mul]
    exact mul_le_mul_of_nonneg_right (hB R hR) hpos
  have hpart := ae_eq_openCubeSet_iUnion_cellpair_descendants Q n
  rw [setIntegral_congr_set hpart, setIntegral_congr_set (f := e Q) hpart]
  change (∫ x in ⋃ R ∈ (S : Set (Homogenization.TriadicCube d)), openCubeSet R, p x) ≤
    B * ∫ x in ⋃ R ∈ (S : Set (Homogenization.TriadicCube d)), openCubeSet R, e Q x
  have hps := integral_biUnion_finset (μ := volume) (f := p)
    S (fun R _ => measurableSet_openCubeSet R) hdis hp
  have hes := integral_biUnion_finset (μ := volume) (f := e Q)
    S (fun R _ => measurableSet_openCubeSet R) hdis (fun _ hR => hI hR)
  simp only [Finset.mem_coe]
  rw [hps, hes, Finset.mul_sum]
  exact Finset.sum_le_sum hcell

end SpontaneousStochasticity.Cellpair
