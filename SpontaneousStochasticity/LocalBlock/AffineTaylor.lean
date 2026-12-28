module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.Calculus.MeanValue

/-! # The cell Taylor estimate with the slope fixed at the parent center -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder

private theorem localBlock_toEuc_sub_le_cube_radius {d : ℕ} {R : ℝ} (hR : 0 < R)
    {z x : Vec d} (hx : x ∈ openCube z R) :
    ‖(toEuc x : EuclideanSpace ℝ (Fin d)) - toEuc z‖ ≤ Real.sqrt d * (R / 2) := by
  rw [← map_sub]
  refine (norm_toEuc_le (x - z)).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [← dist_eq_norm]
  rw [Classical.openCube_eq_supBall z hR, Metric.mem_ball] at hx
  exact hx.le

private theorem localBlock_taylor_on_convex {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (hv : ContDiff ℝ 2 v)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Convex ℝ S)
    {z y x : EuclideanSpace ℝ (Fin d)} (hz : z ∈ S) (hy : y ∈ S) (hx : x ∈ S)
    {A R : ℝ} (hA : 0 ≤ A) (hD : ∀ q ∈ S, ‖fderiv ℝ (fderiv ℝ v) q‖ ≤ A)
    (hR : ∀ q ∈ S, ‖q - z‖ ≤ R) :
    |v x - v y - fderiv ℝ v z (x - y)| ≤ A * R * ‖x - y‖ := by
  have hv₁ := (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hv₀ := hv.differentiable (by norm_num)
  rw [← Real.norm_eq_abs]
  refine hS.norm_image_sub_le_of_norm_fderiv_le' (fun q _ => hv₀ q) ?_ hy hx
  intro q hq
  exact (hS.norm_image_sub_le_of_norm_fderiv_le (fun p _ => hv₁ p) hD hz hq).trans
    (mul_le_mul_of_nonneg_left (hR q hq) hA)

/-- Taylor's estimate for the affine approximation. The
slope is the derivative at the parent center, while the intercept is
normalized at the child center. The Hessian bound supplies the factor
`3^(-k₂)` after division by the child side. -/
theorem localBlock_affineTaylor {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hv : ContDiff ℝ 2 v) {j n1 k2 : ℤ} {z y : Vec d} {C : ℝ} (hC : 0 ≤ C)
    (hsub : openCube y ((3 : ℝ) ^ (j + 2)) ⊆ openCube z ((3 : ℝ) ^ (n1 + 2)))
    (hH : ∀ q ∈ openCube z ((3 : ℝ) ^ (n1 + 2)),
      ‖fderiv ℝ (fderiv ℝ v) (toEuc q)‖ ≤ C * (3 : ℝ) ^ (-(n1 + k2))) :
    let p := fderiv ℝ v (toEuc z)
    let c := v (toEuc y) - p (toEuc y)
    ∀ x ∈ openCube y ((3 : ℝ) ^ (j + 2)),
      (3 : ℝ) ^ (-j) * |v (toEuc x) - p (toEuc x) - c| ≤
        (81 / 4 * (d : ℝ) * C) * (3 : ℝ) ^ (-k2) := by
  intro p c x hx
  let U := openCube z ((3 : ℝ) ^ (n1 + 2))
  let S := (toEuc : Vec d → EuclideanSpace ℝ (Fin d)) '' U
  have hU : U = Metric.ball z ((3 : ℝ) ^ (n1 + 2) / 2) :=
    Classical.openCube_eq_supBall z (by positivity)
  have hS : Convex ℝ S := by
    have hc : Convex ℝ U := hU ▸ convex_ball z _
    exact hc.linear_image toEuc.toLinearEquiv.toLinearMap
  have hz : z ∈ U := by rw [hU]; exact Metric.mem_ball_self (by positivity)
  have hy : y ∈ openCube y ((3 : ℝ) ^ (j + 2)) := by
    rw [Classical.openCube_eq_supBall y (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have hr (q : EuclideanSpace ℝ (Fin d)) (hq : q ∈ S) :
      ‖q - toEuc z‖ ≤ Real.sqrt d * ((3 : ℝ) ^ (n1 + 2) / 2) := by
    obtain ⟨t, ht, rfl⟩ := hq
    exact localBlock_toEuc_sub_le_cube_radius (by positivity) ht
  have hh (q : EuclideanSpace ℝ (Fin d)) (hq : q ∈ S) :
      ‖fderiv ℝ (fderiv ℝ v) q‖ ≤ C * (3 : ℝ) ^ (-(n1 + k2)) := by
    obtain ⟨t, ht, rfl⟩ := hq
    exact hH t ht
  have ht := localBlock_taylor_on_convex v hv hS ⟨z, hz, rfl⟩ ⟨y, hsub hy, rfl⟩
    ⟨x, hsub hx, rfl⟩ (by positivity) hh hr
  have he : v (toEuc x) - p (toEuc x) - c =
      v (toEuc x) - v (toEuc y) - p (toEuc x - toEuc y) := by
    rw [map_sub]
    dsimp [c]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  have hd := localBlock_toEuc_sub_le_cube_radius (by positivity) hx
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity))
    (by positivity)).trans_eq ?_
  have hpow : (3 : ℝ) ^ (-j) * (3 : ℝ) ^ (-(n1 + k2)) *
      (3 : ℝ) ^ (n1 + 2) * (3 : ℝ) ^ (j + 2) =
      81 * (3 : ℝ) ^ (-k2) := by
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      show -j + -(n1 + k2) + (n1 + 2) + (j + 2) = 4 + -k2 by omega,
      zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hs : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = d := Real.mul_self_sqrt (by positivity)
  calc
    _ = (C / 4) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) *
        ((3 : ℝ) ^ (-j) * (3 : ℝ) ^ (-(n1 + k2)) * (3 : ℝ) ^ (n1 + 2) * (3 : ℝ) ^ (j + 2)) := by
      ring
    _ = _ := by rw [hs, hpow]; ring

end SpontaneousStochasticity.LocalBlock
