module

public import SpontaneousStochasticity.Cellpair.DivergenceFreeAverage
import Homogenization.Sobolev.PotentialSolenoidalL2Recovery
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! # Restriction and testing on strict subcells -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory

private theorem cellpair_isSolenoidalOn_restrict {d : ℕ} {U V : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn V)] (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {j : Vec d → Vec d} (hj : MemVectorL2 V j) (hj0 : IsSolenoidalOn U j) :
    IsSolenoidalOn V j := by
  apply IsSolenoidalOn.of_test_of_contDiff_of_memVectorL2 hj hV
  intro φ hφ hc hs
  have hzero (x : Vec d) (hx : x ∉ V) :
      vecDot (j x) (fun i => fderiv ℝ φ x (basisVec i)) = 0 := by
    have hnot : x ∉ tsupport (fderiv ℝ φ) := fun h =>
      hx (hs (tsupport_fderiv_subset ℝ h))
    have hφx : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    rw [hφx]
    simp only [zero_apply, vecDot, mul_zero, Finset.sum_const_zero]
  have hzeroU (x : Vec d) (hx : x ∉ U) :
      vecDot (j x) (fun i => fderiv ℝ φ x (basisVec i)) = 0 :=
    hzero x (fun hxV => hx (hVU hxV))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU]
  exact hj0.test_of_contDiff hU hφ hc (hs.trans hVU)

/-- Restricting a gradient and its divergence-free current to a descendant
preserves the hypotheses of the pure-current test. -/
theorem sq_cellpair_gradient_average_on_descendant {d : ℕ} [NeZero d]
    {Q R : Homogenization.TriadicCube d} {n : ℕ} (hR : R ∈ descendantsAtDepth Q n)
    (a : CoeffOn (cubeDomain R)) (v : H1Function (openCubeSet Q))
    {j : Vec d → Vec d} (hj : MemVectorL2 (openCubeSet Q) j)
    (hj0 : IsSolenoidalOn (openCubeSet Q) j) :
    let X : DoubledField d := ⟨v.grad, j⟩
    ‖HilbertVec.ofVec (averageVec (cubeDomain R) v.grad)‖ ^ 2 ≤
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R) a) *
        Book.Ch02.average (cubeDomain R) (doubledBlockPairingIntegrand (cubeDomain R) a X X) := by
  let V := (cubeDomain R : Set (Vec d))
  let U := (cubeDomain Q : Set (Vec d))
  have hVU : V ⊆ U := openCubeSet_subset_of_mem_descendantsAtDepth hR
  have hVr : MemVectorL2 V j := hj.mono_measure (Measure.restrict_mono hVU le_rfl)
  have hsol := cellpair_isSolenoidalOn_restrict (cubeDomain Q).isOpen
    (cubeDomain R).isOpen hVU hVr hj0
  exact sq_cellpair_gradient_average_le_of_solenoidal (cubeDomain R) a (v.restrict (cubeDomain R).isOpen hVU) hVr hsol

end SpontaneousStochasticity.Cellpair
