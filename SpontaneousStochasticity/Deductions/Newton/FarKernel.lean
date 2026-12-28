module

public import SpontaneousStochasticity.Newton.Kernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.Abel

/-!
# Difference estimates for the Newtonian kernel

The estimate away from the pole uses a scalar mean value estimate for the inverse power.
Ported from elliptic_regularity@1e29da02bcc6e3c2359a5b8e0559e76d02ec4002: PDEFoundation/Analysis/Newtonian/Potential/KernelLipschitz.lean
-/

public section

open Set

namespace SpontaneousStochasticity.Deductions.Newton

open SpontaneousStochasticity.Newton

private theorem inv_pow_antitone (d : ℕ) {m t : ℝ} (hm : 0 < m) (ht : m ≤ t) :
    t ^ (-(d : ℤ)) ≤ m ^ (-(d : ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos hm d) (pow_le_pow_left₀ hm.le ht d)

private theorem abs_inv_pow_sub_le (d : ℕ) {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |x ^ (-(d : ℤ)) - y ^ (-(d : ℤ))| ≤ d * m ^ (-(d : ℤ) - 1) * |x - y| := by
  have hderiv : ∀ t ∈ Ici m, HasDerivAt (fun s : ℝ => s ^ (-(d : ℤ)))
      (((-(d : ℤ) : ℤ) : ℝ) * t ^ (-(d : ℤ) - 1)) t := fun t ht =>
    hasDerivAt_zpow (-(d : ℤ)) t (Or.inl (hm.trans_le ht).ne')
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s : ℝ => s ^ (-(d : ℤ)))
    (C := d * m ^ (-(d : ℤ) - 1)) (s := Ici m)
    (fun t ht => (hderiv t ht).differentiableAt)
    (fun t ht => by
      rw [(hderiv t ht).deriv, Real.norm_eq_abs, abs_mul,
        abs_of_pos (zpow_pos (hm.trans_le ht) _)]
      have hc : |((-(d : ℤ) : ℤ) : ℝ)| = d := by simp
      rw [hc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have he : -(d : ℤ) - 1 = -((d + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [he]
      exact inv_pow_antitone (d + 1) hm ht)
    (convex_Ici m) hy hx
  simpa only [Real.norm_eq_abs] using hb

/-- Away from the pole, the difference of the Newtonian kernels is bounded by the
displacement times the inverse dimension power of the distance. -/
theorem kernel_far {d : ℕ} (hd : 0 < d) {u v : EuclideanSpace ℝ (Fin d)}
    (hu : 0 < ‖u‖) (hfar : 2 * ‖u - v‖ ≤ ‖u‖) :
    ‖newtonKernel u - newtonKernel v‖ ≤
      (newtonSphereArea d)⁻¹ * ((1 + 2 * d) * (2 : ℝ) ^ d) *
        (‖u - v‖ * ‖u‖ ^ (-(d : ℝ))) := by
  let m := ‖u‖ / 2
  have hm : 0 < m := half_pos hu
  have hδ : ‖u - v‖ ≤ m := (le_div_iff₀ (by norm_num)).2 (by linarith only [hfar])
  have huv := norm_sub_norm_le u v
  have hmu : m ≤ ‖u‖ := by dsimp [m]; linarith only [hu]
  have hmv : m ≤ ‖v‖ := by dsimp [m] at hδ ⊢; linarith only [hδ, huv]
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun w => ‖w‖ ^ (-(d : ℤ))
  have hg (w : EuclideanSpace ℝ (Fin d)) :
      newtonKernel w = (newtonSphereArea d)⁻¹ • g w • w := by
    simp only [newtonKernel, g, zpow_neg, zpow_natCast]
  have he : newtonKernel u - newtonKernel v =
      (newtonSphereArea d)⁻¹ • (g v • (u - v) + (g u - g v) • u) := by
    rw [hg u, hg v, ← smul_sub]
    congr 1
    simp only [smul_sub, sub_smul]
    abel
  have ha := inv_nonneg.mpr (newton_sphereArea_pos hd).le
  have hgap : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
  have hb : |g u - g v| ≤ d * m ^ (-(d : ℤ) - 1) * ‖u - v‖ :=
    (abs_inv_pow_sub_le d hm hmu hmv).trans <|
      mul_le_mul_of_nonneg_left hgap (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hm.le _))
  have hgv : |g v| ≤ m ^ (-(d : ℤ)) := by
    rw [abs_of_nonneg (zpow_nonneg (norm_nonneg v) _)]
    exact inv_pow_antitone d hm hmv
  have hmprod : m * m ^ (-(d : ℤ) - 1) = m ^ (-(d : ℤ)) := by
    rw [← zpow_one_add₀ hm.ne']
    congr 1
    ring
  have hscale : m ^ (-(d : ℤ)) = (2 : ℝ) ^ d * ‖u‖ ^ (-(d : ℝ)) := by
    rw [show m = ‖u‖ / 2 from rfl, div_zpow, zpow_neg (‖u‖), zpow_neg (2 : ℝ),
      zpow_natCast, zpow_natCast, Real.rpow_neg hu.le, Real.rpow_natCast, div_inv_eq_mul, mul_comm]
  rw [he, norm_smul, Real.norm_of_nonneg ha, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  calc
    _ ≤ |g v| * ‖u - v‖ + |g u - g v| * ‖u‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (g v • (u - v)) ((g u - g v) • u)
    _ ≤ m ^ (-(d : ℤ)) * ‖u - v‖ + (d * m ^ (-(d : ℤ) - 1) * ‖u - v‖) * ‖u‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hgv (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    _ = (1 + 2 * d) * (2 : ℝ) ^ d * (‖u - v‖ * ‖u‖ ^ (-(d : ℝ))) := by
      have h2 : ‖u‖ = 2 * m := by dsimp [m]; ring
      conv_lhs => arg 2; arg 2; rw [h2]
      rw [show (d : ℝ) * m ^ (-(d : ℤ) - 1) * ‖u - v‖ * (2 * m) =
          2 * d * ‖u - v‖ * (m * m ^ (-(d : ℤ) - 1)) by ring, hmprod, hscale]
      ring

end SpontaneousStochasticity.Deductions.Newton
