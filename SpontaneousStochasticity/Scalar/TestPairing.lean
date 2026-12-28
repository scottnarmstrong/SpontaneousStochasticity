module

public import SpontaneousStochasticity.Scalar.SpatialGraph
import Homogenization.Ambient.BlockMatrix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Continuous spatial test pairings in the scalar equation -/

public section

namespace SpontaneousStochasticity.Scalar

open Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace

/-- Pair a scalar with a smooth compactly supported test function. -/
noncomputable def scalarTestPairing {d : ℕ} (phi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    ScalarL2 (Set.univ : Set (Vec d)) →L[ℝ] ℝ :=
  innerSLFlip ℝ ((phi.contDiff.continuous.memLp_of_hasCompactSupport phi.hasCompactSupport).toLp phi)

/-- The scalar test pairing is the usual spatial integral. -/
theorem scalarTestPairing_apply {d : ℕ} (phi : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (u : ScalarL2 (Set.univ : Set (Vec d))) :
    scalarTestPairing phi u = ∫ x, u x * phi x := by
  let hphi : MemLp (⇑phi) 2 (volumeMeasureOn (Set.univ : Set (Vec d))) :=
    phi.contDiff.continuous.memLp_of_hasCompactSupport phi.hasCompactSupport
  change innerSLFlip ℝ (hphi.toLp phi) u = _
  rw [innerSLFlip_apply_apply, scalarInner_eq_integral, setIntegral_univ]
  apply integral_congr_ae
  exact ((ae_restrict_iff' MeasurableSet.univ).mp hphi.coeFn_toLp).mono
    (fun x hx => congrArg (u x * ·) (hx (mem_univ _)))

private noncomputable def scalarAdjointTest {d : ℕ} (A : Vec d → Mat d)
    (phi : 𝓓((⊤ : Opens (Vec d)), ℝ)) (x : Vec d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 <| matVecMul (matTranspose (A x)) (fun i => fderiv ℝ (⇑phi) x (basisVec i))

private theorem scalarAdjointTest_memLp {d : ℕ} {A : Vec d → Mat d} (hA : Continuous A)
    (phi : 𝓓((⊤ : Opens (Vec d)), ℝ)) : MemLp (scalarAdjointTest A phi) 2 volume := by
  have hDeriv : Continuous (fderiv ℝ (⇑phi)) := phi.contDiff.continuous_fderiv (by norm_num)
  have hf : Continuous (scalarAdjointTest A phi) := by
    change Continuous ((HilbertVec.continuousLinearEquivVec d).symm ∘ _)
    apply (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp
    apply continuous_pi
    intro i
    unfold matVecMul matTranspose Matrix.transpose
    exact continuous_finsetSum _ fun j _ =>
      (((continuous_apply i).comp ((continuous_apply j).comp hA))).mul (hDeriv.clm_apply continuous_const)
  have hs : HasCompactSupport (scalarAdjointTest A phi) := by
    apply phi.hasCompactSupport.fderiv (𝕜 := ℝ) |>.mono
    intro x hx
    contrapose! hx
    simp only [Function.notMem_support] at hx ⊢
    rw [scalarAdjointTest, hx]
    change WithLp.toLp 2 (matVecMul (matTranspose (A x)) (0 : Vec d)) = 0
    rw [matVecMul_zero]
    rfl
  exact hf.memLp_of_hasCompactSupport hs

/-- Pair the divergence-form flux of a spatial `L²` gradient with the gradient of a test. -/
noncomputable def scalarFluxPairing {d : ℕ} (A : Vec d → Mat d) (hA : Continuous A)
    (phi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)) →L[ℝ] ℝ :=
  innerSLFlip ℝ ((scalarAdjointTest_memLp hA phi).toLp (scalarAdjointTest A phi))

/-- Compact support localizes the flux pairing even when the coefficient grows at infinity. -/
theorem scalarFluxPairing_apply {d : ℕ} (A : Vec d → Mat d) (hA : Continuous A)
    (phi : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (D : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    scalarFluxPairing A hA phi D = ∫ x,
      vecDot (matVecMul (A x) (WithLp.ofLp (D x))) (fun i => fderiv ℝ (⇑phi) x (basisVec i)) := by
  let hmem := scalarAdjointTest_memLp hA phi
  change innerSLFlip ℝ (hmem.toLp _) D = _
  rw [innerSLFlip_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx, HilbertVec.inner_def, show HilbertVec.toVec (scalarAdjointTest A phi x) =
      matVecMul (matTranspose (A x)) (fun i => fderiv ℝ (⇑phi) x (basisVec i)) from rfl,
    vecDot_matVecMul_transpose]

end SpontaneousStochasticity.Scalar
