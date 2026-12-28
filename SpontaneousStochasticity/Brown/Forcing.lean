module

public import SpontaneousStochasticity.Newton.NewtonianField
public import Algsuperdiff.Section4.Support.Dirichlet
public import SpontaneousStochasticity.ABKHomogenization.Forcing
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-!
# The scalar load as a divergence load

The Newtonian weak divergence equation extends from compactly supported
smooth tests to the zero-trace tests of the homogenization estimate.
-/

public section

namespace SpontaneousStochasticity.Brown

open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open Homogenization Homogenization.Book.Ch02 MeasureTheory WithLp
open scoped ENNReal

variable {d : ℕ}

private theorem brownian_newton_grad_pairing (φ : Vec d → ℝ) (x v : Vec d) :
    vecDot v (euclideanGradient φ x) = fderiv ℝ φ x v := by
  have hb : (∑ i : Fin d, v i • basisVec i) = v := by
    ext j
    simp [basisVec, Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    _ = ∑ i : Fin d, v i • fderiv ℝ φ x (basisVec i) := rfl
    _ = fderiv ℝ φ x (∑ i : Fin d, v i • basisVec i) := by
      rw [map_sum]
      simp only [map_smul]
    _ = _ := by rw [hb]

/-- The Newtonian load and its Hölder bound in the carriers of Theorem B. -/
theorem brownian_newton_divergence (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (z : Vec d) (m : ℤ) (w : Vec d → ℝ),
        let a := (3 : ℝ) ^ m
        let Q := openCube z a
        let mu := volume.restrict Q
        MemLp w ∞ mu →
        ∃ (g : Vec d → Vec d) (K : ℝ), 0 ≤ K ∧
          (3 : ℝ) ^ ((m : ℝ) / 2) * K ≤ C * a * lpNorm w ∞ mu ∧
          (∀ x ∈ Q, ∀ y ∈ Q, vecNorm (g x - g y) ≤ K * Real.sqrt (vecNorm (x - y))) ∧
          (∀ φ : H10Function Q,
            ∫ x in Q, vecDot (g x) (φ.toH1Function.grad x) =
              -(∫ x in Q, w x * φ.toH1Function.toFun x)) := by
  obtain ⟨C, hC, hNewton⟩ := Newton.newtonian_field d hd
  refine ⟨2 * C, by positivity, ?_⟩
  intro z m w a Q mu hw
  obtain ⟨hdiv, hF, _, hHolder⟩ := hNewton z m w hw
  let g (x : Vec d) : Vec d := ofLp (Newton.newtonField z a w x)
  let scale := (3 : ℝ) ^ ((m : ℝ) / 2)
  have hscale : 0 < scale := Real.rpow_pos_of_pos (by norm_num) _
  let K := (2 * C * a * lpNorm w ∞ mu) / scale
  have hK : 0 ≤ K := div_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg (by norm_num) _)) lpNorm_nonneg)
    hscale.le
  refine ⟨g, K, hK, ?_, ?_, ?_⟩
  · change scale * ((2 * C * a * lpNorm w ∞ mu) / scale) ≤ 2 * C * a * lpNorm w ∞ mu
    rw [mul_comm scale, div_mul_cancel₀ _ hscale.ne']
  · intro x hx y hy
    have h := hHolder (1 / 2) (by norm_num) (by norm_num)
      x (subset_closure hx) y (subset_closure hy)
    have hnorm (v : Vec d) : vecNorm v = ‖(toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
      rw [← euclideanNorm_eq_norm_ofVec, euclideanNorm, ← vecNorm_sq_eq_vecNormSq,
        Real.sqrt_sq (vecNorm_nonneg _)]
    rw [hnorm (g x - g y), hnorm (x - y), Real.sqrt_eq_rpow]
    change ‖Newton.newtonField z a w x - Newton.newtonField z a w y‖ ≤ K * _
    change _ ≤ (2 * C * a * lpNorm w ∞ mu) / scale * _
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hscale).2
    rw [mul_comm _ scale]
    have he : (1 / 2 : ℝ) * (m : ℝ) = (m : ℝ) / 2 := by ring
    rw [he] at h
    convert h using 1
    ring
  · let : IsFiniteMeasure mu := (Resolvent.killed_openCube_domain z a).isFiniteMeasure_restrict_volume
    have hF2 : MemLp (Newton.newtonField z a w) 2 mu := hF.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)
    have hg2 (i : Fin d) : MemLp (fun x => g x i) 2 (volume.restrict Q) :=
      hF2.continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)
    have hw2 : MemLp (-w) 2 (volume.restrict Q) := (hw.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)).neg
    intro φ
    have htest := Resolvent.killed_flux_weak_of_smooth hg2 hw2 (by
      intro ψ hs hc hsub
      simp only [brownian_newton_grad_pairing, Pi.neg_apply, neg_mul, integral_neg]
      exact hdiv ψ (hs.of_le (by simp)) hc hsub) φ
    simpa only [Pi.neg_apply, neg_mul, integral_neg] using htest

end SpontaneousStochasticity.Brown
