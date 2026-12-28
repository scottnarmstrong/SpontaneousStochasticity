module

public import Homogenization.Sobolev.H1.Definitions
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.SmoothLimit
import Homogenization.Sobolev.H1.BasicLemmas

/-! # Smooth gradient tests and weak derivatives -/

public section

namespace SpontaneousStochasticity.Deductions.Rigidity

open Homogenization MeasureTheory Filter
open scoped ENNReal Topology

/-- Compactly supported gradient tests identify the zero weak gradient of an
(L^2) limit. -/
theorem weakGradient_zero_of_smooth_tests {d : ℕ} {U : Set (Vec d)}
    (v : ℕ → H1Function U) (u : Vec d → ℝ) (hu : MemL2On U u)
    (hconv : Tendsto (fun n => eLpNorm (fun x => (v n).toFun x - u x) 2
      (volume.restrict U)) atTop (𝓝 0))
    (htest : ∀ ψ : Vec d → Vec d, ContDiff ℝ (⊤ : ℕ∞) ψ →
      Tendsto (fun n => ∫ x in U, vecDot ((v n).grad x) (ψ x))
        atTop (𝓝 0)) :
    HasWeakGradientOn U u (fun _ => 0) := by
  classical
  intro i φ hφ hc hs
  have hd (j : Fin d) : MemL2On U (fun x => fderiv ℝ φ x (basisVec j)) := by
    have hcont : Continuous (fun x => fderiv ℝ φ x (basisVec j)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hcont.memLp_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) (basisVec j))
  let ψ (x : Vec d) : Vec d := φ x • basisVec i
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.smul contDiff_const
  have htest' : Tendsto (fun n => ∫ x in U, (v n).grad x i * φ x) atTop (𝓝 0) := by
    convert htest ψ hψ using 1
    funext n
    apply integral_congr_ae
    filter_upwards with x
    simp only [ψ, vecDot, Pi.smul_apply, smul_eq_mul, basisVec_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hlim := tendsto_integral_mul_of_tendsto_toScalarL2 (hd i) (fun n => (v n).memL2)
    hu (tendsto_toScalarL2_of_tendsto_eLpNorm (fun n => (v n).memL2) hu hconv)
  simp_rw [mul_comm (fderiv ℝ φ _ (basisVec i))] at hlim
  have hlim' := htest'.neg
  rw [neg_zero] at hlim'
  simp_rw [← fun n => (v n).hasWeakGradient i φ hφ hc hs] at hlim'
  have he := tendsto_nhds_unique hlim hlim'
  simpa only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] using he

end SpontaneousStochasticity.Deductions.Rigidity
