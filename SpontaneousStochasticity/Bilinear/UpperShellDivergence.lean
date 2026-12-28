module

public import SpontaneousStochasticity.ABKHomogenization.UpperShellSize
public import Algsuperdiff.Section5.Support.SkewTransfer
import SpontaneousStochasticity.Perturb.DivergenceBound
import SpontaneousStochasticity.Perturb.SmoothLoad
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section5.Support.ShellPerturbation
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Mathlib.Analysis.Calculus.MeanValue

/-! # The cell-scale size and Lipschitz bound for the upper-shell divergence -/

public section

namespace SpontaneousStochasticity.Bilinear

open ABKHomogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open Homogenization MeasureTheory Perturb Set
open scoped ENNReal Matrix.Norms.Elementwise

/-- Convert the two components of H_{n,z} into the bounds used by the
centered product rule. -/
theorem bilinear_upper_shell_divergence_bounds {d : ℕ} {γ : ℝ} (hγ : γ < 1)
    (j : OmegaReg d γ) (n : ℤ) (z : Vec d) :
    let a := (3 : ℝ) ^ n
    let U := openCube z ((3 : ℝ) ^ (n + 1))
    let H := upperShellSize j n z
    let D := matFieldDiv (upperShellField j n z)
    H < ⊤ ∧ Continuous D ∧
      (∀ x ∈ U, ‖HilbertVec.ofVec (D x)‖ ≤ (d : ℝ) ^ 2 * a⁻¹ * H.toReal) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖HilbertVec.ofVec (D x) - HilbertVec.ofVec (D y)‖ ≤
        (d : ℝ) ^ 5 * (a ^ 2)⁻¹ * H.toReal * euclideanDist x y := by
  intro a U H D
  let k := upperShellField j n z
  let L := fderiv ℝ k
  let S := fderiv ℝ L
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hr : 0 < (3 : ℝ) ^ (n + 1) := zpow_pos (by norm_num) _
  have hU : IsOpen U := by
    dsimp only [U]
    rw [Classical.openCube_eq_supBall _ hr]
    exact Metric.isOpen_ball
  have hK : IsCompact (closure U) := by
    dsimp only [U]
    rw [Classical.closure_openCube_eq_supClosedBall _ hr]
    exact isCompact_closedBall _ _
  have hconv : Convex ℝ U := by
    dsimp only [U]
    rw [Classical.openCube_eq_supBall _ hr]
    exact convex_ball _ _
  have hk := upperShellField_contDiff hγ j n z
  have hk₁ : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have hL : ContDiff ℝ 1 L := ((contDiff_succ_iff_fderiv (n := 1)).mp hk).2.2
  have hS : Continuous S := hL.continuous_fderiv (by norm_num)
  have hLmem : MemLp (fun x => ShellField.matrixDerivativeNorm (L x)) ⊤ (volume.restrict U) :=
    perturb_memLp_top_of_continuousOn_closure hU.measurableSet hK
      (ShellField.matrixDerivativeNorm_continuous.comp hL.continuous).continuousOn
  have hSmem : MemLp (fun x => ShellField.matrixSecondDerivativeNorm (S x)) ⊤ (volume.restrict U) :=
    perturb_memLp_top_of_continuousOn_closure hU.measurableSet hK
      (ShellField.matrixSecondDerivativeNorm_continuous.comp hS).continuousOn
  have hH : H < ⊤ := by
    change upperShellSize j n z < ⊤
    rw [upperShellSize_eq_eLpNorm hγ]
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLmem.eLpNorm_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSmem.eLpNorm_lt_top⟩
  have hLpt (x : Vec d) (hx : x ∈ U) :
      ShellField.matrixDerivativeNorm (L x) ≤ a⁻¹ * H.toReal := by
    have h : ENNReal.ofReal a * ENNReal.ofReal (ShellField.matrixDerivativeNorm (L x)) ≤ H := by
      change _ ≤ upperShellSize j n z
      unfold upperShellSize
      exact (mul_le_mul_right (le_iSup (fun y : U =>
        ENNReal.ofReal (ShellField.matrixDerivativeNorm (L y))) ⟨x, hx⟩) _).trans (le_add_right le_rfl)
    rw [← ENNReal.ofReal_mul ha.le] at h
    have h' := ENNReal.toReal_mono hH.ne h
    rw [ENNReal.toReal_ofReal (mul_nonneg ha.le (ShellField.matrixDerivativeNorm_nonneg _))] at h'
    exact (le_inv_mul_iff₀ ha).2 h'
  have hSpt (x : Vec d) (hx : x ∈ U) :
      ShellField.matrixSecondDerivativeNorm (S x) ≤ (a ^ 2)⁻¹ * H.toReal := by
    have ha₂ : (3 : ℝ) ^ (2 * n : ℤ) = a ^ 2 := by rw [two_mul, zpow_add₀ (by norm_num), sq]
    have h : ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (ShellField.matrixSecondDerivativeNorm (S x)) ≤ H := by
      change _ ≤ upperShellSize j n z
      unfold upperShellSize
      rw [ha₂]
      exact (mul_le_mul_right (le_iSup (fun y : U =>
        ENNReal.ofReal (ShellField.matrixSecondDerivativeNorm (S y))) ⟨x, hx⟩) _).trans (le_add_left le_rfl)
    rw [← ENNReal.ofReal_mul (sq_nonneg a)] at h
    have h' := ENNReal.toReal_mono hH.ne h
    have hnon : 0 ≤ a ^ (2 : ℕ) * ShellField.matrixSecondDerivativeNorm (S x) :=
      mul_nonneg (sq_nonneg a) (ShellField.matrixSecondDerivativeNorm_nonneg _)
    rw [ENNReal.toReal_ofReal hnon] at h'
    exact (le_inv_mul_iff₀ (sq_pos_of_pos ha)).2 h'
  have hread (x : Vec d) (hx : x ∈ U) : fderivWithin ℝ k (closure U) x = L x :=
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hU.mem_nhds hx) subset_closure)
  obtain ⟨hb₁, hb₂⟩ := perturb_matFieldDiv_bounds hU hk₁.contDiffOn
  refine ⟨hH, continuous_pi fun i =>
    continuous_matFieldDiv_apply (fun p q => contDiff_pi.mp (contDiff_pi.mp hk₁ p) q) i, ?_, ?_⟩
  · intro x hx
    have h := hb₁ x hx
    rw [hread x hx] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hLpt x hx) (sq_nonneg _)).trans_eq (by ring))
  · intro x hx y hy
    have h := hb₂ x hx y hy
    rw [hread x hx, hread y hy] at h
    have hSbound (v : Vec d) (hv : v ∈ U) :
        ‖S v‖ ≤ (d : ℝ) * ((a ^ 2)⁻¹ * H.toReal) :=
      (norm_le_dim_mul_matrixSecondDerivativeNorm _).trans
        (mul_le_mul_of_nonneg_left (hSpt v hv) (Nat.cast_nonneg _))
    have hM := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun v _ => (hL.differentiable (by norm_num)).differentiableAt (x := v)) hSbound hy hx
    have hmetric : ‖x - y‖ ≤ euclideanDist x y := by
      rw [euclideanDist]
      exact norm_le_euclideanNorm _
    have hd := ShellField.matrixDerivativeNorm_le_sq_mul_norm (L x - L y)
    calc
      _ ≤ (d : ℝ) ^ 2 * ShellField.matrixDerivativeNorm (L x - L y) := h
      _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * ‖L x - L y‖) :=
        mul_le_mul_of_nonneg_left hd (sq_nonneg _)
      _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 *
          ((d : ℝ) * ((a ^ 2)⁻¹ * H.toReal) * euclideanDist x y)) := by
        gcongr
        exact hM.trans (mul_le_mul_of_nonneg_left hmetric (by positivity))
      _ = _ := by ring

end SpontaneousStochasticity.Bilinear
