module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.H1.Definitions
import SpontaneousStochasticity.Trace.Density
import Homogenization.Sobolev.Foundations.PoincareW1p.Core
import Homogenization.Sobolev.W1p.FiniteMeasureDowngrade
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.SmoothLimit
import Homogenization.Sobolev.H1.BasicLemmas
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Interior gradient tests and constancy on the cube -/

public section

namespace SpontaneousStochasticity.Rigidity

open Homogenization MeasureTheory Filter
open scoped ENNReal Topology

/-- Compactly supported gradient tests identify the zero weak gradient of an
(L^2) limit. -/
theorem rigidity_hasWeakGradient_zero {d : ℕ} {U : Set (Vec d)}
    (v : ℕ → H1Function U) (u : Vec d → ℝ) (hu : MemL2On U u)
    (hconv : Tendsto (fun n => eLpNorm (fun x => (v n).toFun x - u x) 2
      (volume.restrict U)) atTop (𝓝 0))
    (htest : ∀ V : Fin d → H1Function U,
      Tendsto (fun n => ∫ x in U, vecDot ((v n).grad x) (fun l => (V l).toFun x))
        atTop (𝓝 0)) :
    HasWeakGradientOn U u (fun _ => 0) := by
  classical
  intro i φ hφ hc hs
  have hm : MemL2On U φ :=
    hφ.continuous.memLp_of_hasCompactSupport hc
  have hd (j : Fin d) : MemL2On U (fun x => fderiv ℝ φ x (basisVec j)) := by
    have hcont : Continuous (fun x => fderiv ℝ φ x (basisVec j)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hcont.memLp_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) (basisVec j))
  let w : H1Function U :=
    ⟨φ, fun x j => fderiv ℝ φ x (basisVec j), hm, hd,
      fun _ => HasWeakPartialDerivOn.of_contDiff (hφ.of_le (by simp))⟩
  let V (j : Fin d) : H1Function U := if j = i then w else 0
  have hV (x : Vec d) : (fun j => (V j).toFun x) = φ x • basisVec i := by
    funext j
    by_cases hj : j = i
    · simp [V, hj, w]
    · simp [V, hj, H1Function.zero_toFun]
  have htest' : Tendsto (fun n => ∫ x in U, (v n).grad x i * φ x) atTop (𝓝 0) := by
    convert htest V using 1
    funext n
    apply integral_congr_ae
    filter_upwards with x
    rw [hV]
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, basisVec_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hlim := tendsto_integral_mul_of_tendsto_toScalarL2 (hd i) (fun n => (v n).memL2)
    hu (tendsto_toScalarL2_of_tendsto_eLpNorm (fun n => (v n).memL2) hu hconv)
  simp_rw [mul_comm (fderiv ℝ φ _ (basisVec i))] at hlim
  have hlim' := htest'.neg
  rw [neg_zero] at hlim'
  simp_rw [← fun n => (v n).hasWeakGradient i φ hφ hc hs] at hlim'
  have he := tendsto_nhds_unique hlim hlim'
  simpa only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] using he

/-- The cube Poincaré inequality makes an (L^2) function with zero weak
gradient almost everywhere constant. -/
theorem rigidity_ae_const_of_zero_gradient {d : ℕ} [NeZero d] {z : Vec d} {r : ℝ}
    (u : Vec d → ℝ) (hu : MemL2On (openCube z r) u)
    (hgrad : HasWeakGradientOn (openCube z r) u (fun _ => 0)) :
    ∃ c : ℝ, u =ᵐ[volume.restrict (openCube z r)] fun _ => c := by
  let U := openCube z r
  have hU := Trace.trace_openCube_domain z r
  let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
  let v : H1Function U := ⟨u, fun _ => 0, hu, fun _ => MemLp.zero, hgrad⟩
  let w := v.toW1pOfExponentLETwo FiniteLpExponent.two (by rfl)
  obtain ⟨C, _, hC⟩ := W1pFunction.exists_subAverage_poincare_constant_of_isOpenBoundedConvexDomain
    hU (by norm_num : (1 : ℝ) < 2)
  have he : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [he] at hC
  have hw : w.subAverageLpSeminorm ≤ C * w.gradientCoordLpSeminormSum := hC w
  have hzero : w.grad = fun _ => 0 :=
    H1Function.toW1pOfExponentLETwo_grad v _ _
  have hsum : w.gradientCoordLpSeminormSum = 0 := by
    simp [W1pFunction.gradientCoordLpSeminormSum, W1pFunction.gradCoordLpSeminorm, hzero]
  rw [hsum, mul_zero] at hw
  let c := integralAverage U u
  refine ⟨c, ?_⟩
  have hmem : MemLp (fun x => u x - c) 2 (volume.restrict U) := hu.sub (memLp_const c)
  have hn : (eLpNorm (fun x => u x - c) 2 (volume.restrict U)).toReal = 0 :=
    le_antisymm hw ENNReal.toReal_nonneg
  have hz : eLpNorm (fun x => u x - c) 2 (volume.restrict U) = 0 :=
    by rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top, hn, ENNReal.ofReal_zero]
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hz]
    with x hx
  exact sub_eq_zero.mp hx

end SpontaneousStochasticity.Rigidity
