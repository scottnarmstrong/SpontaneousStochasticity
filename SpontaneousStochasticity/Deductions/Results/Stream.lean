module

public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import SpontaneousStochasticity.Model.OmegaReg.BallBounds
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Local uniform convergence of the two stream series -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open scoped BigOperators Matrix.Norms.Elementwise

/-- Each of the two series defining the anchored stream converges locally uniformly. -/
theorem anchoredStream_tendstoLocallyUniformly {d : ℕ} {gamma : ℝ}
    (_hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) :
    TendstoLocallyUniformly
      (fun N : ℕ => fun x : Vec d => ∑ m ∈ Finset.range N, j.1 (- (m : ℤ)) x)
      (fun x : Vec d => ∑' m : ℕ, j.1 (- (m : ℤ)) x) atTop ∧
    TendstoLocallyUniformly
      (fun N : ℕ => fun x : Vec d =>
        ∑ m ∈ Finset.range N, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0))
      (fun x : Vec d => ∑' m : ℕ, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0)) atTop := by
  obtain ⟨C, hC, hbound⟩ := Model.omegaReg_value_deriv_bound j.2
  have hcompact : ∀ K : Set (Vec d), IsCompact K →
      ∃ k : ℕ, ∀ x ∈ K, vecNorm x < (2 : ℝ) ^ k := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Real.sqrt d * R) one_lt_two
    exact ⟨k, fun x hx => ((vecNorm_le_sqrt_dim_mul_norm x).trans
      (mul_le_mul_of_nonneg_left (hR x hx) (Real.sqrt_nonneg _))).trans_lt hk⟩
  have hmajorant (a b r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1) :
      Summable (fun m : ℕ => a * (b + m) * r ^ m) := by
    have hr' : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr]
    refine (((summable_geometric_of_norm_lt_one hr').mul_left b).add
      (summable_pow_mul_geometric_of_norm_lt_one 1 hr')).mul_left a |>.congr ?_
    intro m
    simp only [pow_one]
    ring
  have hsqrt (u : ℝ) (hu : 1 ≤ u) : Real.sqrt u ≤ u :=
    Real.sqrt_le_self_iff.2 (Or.inr hu)
  simp only [tendstoLocallyUniformly_iff_forall_isCompact]
  constructor
  · intro K hK
    obtain ⟨k, hk⟩ := hcompact K hK
    let r : ℝ := (3 : ℝ) ^ (-gamma)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (neg_neg_of_pos _hgamma.1)
    apply tendstoUniformlyOn_tsum_nat (hmajorant C (1 + k) r hr hr₁)
    intro m x hx
    have h := (hbound k (-(m : ℤ)) x (hk x hx)).1
    rw [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, show gamma * -(m : ℝ) = -gamma * (m : ℝ) by ring,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)] at h
    refine h.trans ?_
    gcongr
    exact hsqrt _ ((le_add_of_nonneg_right (Nat.cast_nonneg k)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg m)))
  · intro K hK
    obtain ⟨k, hk⟩ := hcompact K hK
    let r : ℝ := (3 : ℝ) ^ (gamma - 1)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (by linarith only [_hgamma.2])
    apply tendstoUniformlyOn_tsum_nat (hmajorant ((2 : ℝ) ^ k * C * r) (2 + k) r hr hr₁)
    intro m x hx
    let n : ℤ := (m : ℤ) + 1
    have hn : n.natAbs = m + 1 := by
      rw [show n = ((m + 1 : ℕ) : ℤ) by simp [n], Int.natAbs_natCast]
    have hn' : (n : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp [n]
    have hzero : (0 : Vec d) ∈ {y : Vec d | vecNorm y < (2 : ℝ) ^ k} := by
      change vecNorm (0 : Vec d) < (2 : ℝ) ^ k
      simp only [vecNorm, WithLp.toLp_zero, norm_zero]
      positivity
    have hball := Model.omegaBall_convex (d := d) ((2 : ℝ) ^ k)
    have hM := hball.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y _ => ((j.1 n).hasFDerivAt y).hasFDerivWithinAt)
        (fun y hy => (hbound k n y hy).2) hzero (hk x hx)
    rw [sub_zero, hn, hn', Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)] at hM
    have hR : ‖x‖ ≤ (2 : ℝ) ^ k := (ShellField.norm_vec_le_vecNorm x).trans (hk x hx).le
    refine hM.trans ?_
    calc
      C * Real.sqrt (1 + (k : ℝ) + ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1) * ‖x‖ ≤
          C * (1 + (k : ℝ) + ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1) * (2 : ℝ) ^ k := by
        gcongr
        exact hsqrt _ ((le_add_of_nonneg_right (Nat.cast_nonneg k)).trans
          (le_add_of_nonneg_right (Nat.cast_nonneg (m + 1))))
      _ = ((2 : ℝ) ^ k * C * r) * (2 + k + m) * r ^ m := by
        push_cast
        rw [pow_succ]
        ring

end SpontaneousStochasticity.Deductions.Results
