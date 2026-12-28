module

public import SpontaneousStochasticity.Energy.MollifiedGradient
public import SpontaneousStochasticity.Energy.AverageRealization
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The common spatial mollified gradient on the buffered interior -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Radial MeasureTheory Grad
open scoped ENNReal Convolution

/-- On the buffered cube the mollified weak gradient can be obtained by
differentiating the convolution of the potential itself. -/
theorem block_mollified_gradient_readout {d : ℕ} (m : ℤ)
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcs : HasCompactSupport ζ)
    (hs : tsupport ζ ⊆ {y | euclideanNorm y < (1 / 2 : ℝ)})
    (w : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3)))) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))
    let M := radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator w.toFun
    ∀ x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ (m + 2)),
      HilbertVec.ofVec (fun i => (fderiv ℝ M x) (basisVec i)) =
        ∫ y, radialMollifier ζ m (x - y) • HilbertVec.ofVec (w.grad y) := by
  intro Q M x hx
  let k := radialMollifier ζ m
  have hr : 0 < (3 : ℝ) ^ m := by positivity
  have hk : ContDiff ℝ (⊤ : ℕ∞) k := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec d =>
      ((((3 : ℝ) ^ m) ^ d)⁻¹) * ζ (((3 : ℝ) ^ m)⁻¹ • y))
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec d => ((3 : ℝ) ^ m)⁻¹ • y) := by fun_prop
    exact contDiff_const.mul (hζ.comp hc)
  have hkc : HasCompactSupport k := (hcs.comp_smul (inv_ne_zero hr.ne')).mul_left
  have hQ : MeasurableSet Q := by
    change MeasurableSet (openCube (0 : Vec d) _)
    rw [Classical.openCube_eq_supBall 0 (by positivity)]
    exact Metric.isOpen_ball.measurableSet
  have hsQ := block_mollifier_buffered_support m hs hx
  have hz (y : Vec d) (hy : y ∉ Q) : k (x - y) = 0 := by
    by_contra hf
    exact hy (hsQ (subset_tsupport (f := fun z => radialMollifier ζ m (x - z)) hf))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q)
    (fun y hy => by change k (x - y) • _ = _; rw [hz y hy, zero_smul])]
  apply PiLp.ext
  intro i
  have hg := (HilbertVec.ofVecL d).comp_memLp' w.grad_memVectorL2
  have hfin : volume Q < ∞ := by
    change volume (openCube (0 : Vec d) _) < ∞
    rw [Classical.volume_openCube_side 0 (by positivity)]
    exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hfin.ne
  have hker : MemLp (fun y => k (x - y)) ∞ (volume.restrict Q) :=
    (hk.continuous.comp (continuous_const.sub continuous_id)).memLp_top_of_hasCompactSupport
      (hkc.comp_homeomorph (Homeomorph.subLeft x)) _
  have hmem : MemLp (fun y => k (x - y) • HilbertVec.ofVec (w.grad y)) 2 (volume.restrict Q) :=
    hker.smul hg
  have hi := hmem.integrable (by norm_num)
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i
  change _ = L (∫ y in Q, k (x - y) • HilbertVec.ofVec (w.grad y))
  rw [← L.integral_comp_comm hi]
  exact block_mollification_fderiv_coord hQ w hk hkc x hsQ i

end SpontaneousStochasticity.Energy
