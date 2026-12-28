module

public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import SpontaneousStochasticity.Model.OmegaReg.BallBounds
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Local uniform convergence of the series for the stream matrix with shells up to a given scale -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section5.Support
open scoped BigOperators Matrix.Norms.Elementwise

/-- Proposition 3.2: on the regularity event, the sum of the shells of order at most `m`
converges uniformly on bounded sets, for every `m`. -/
theorem cutoffStream_tendstoLocallyUniformly {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (m : ℤ) :
    TendstoLocallyUniformly
      (fun N : ℕ => fun x : Vec d => ∑ i ∈ Finset.range N, j.1 (m - (i : ℤ)) x)
      (fun x : Vec d => ∑' i : ℕ, j.1 (m - (i : ℤ)) x) atTop := by
  obtain ⟨C, hC, hbound⟩ := Model.omegaReg_value_deriv_bound j.2
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (Real.sqrt d * R) one_lt_two
  have hk (x : Vec d) (hx : x ∈ K) : vecNorm x < (2 : ℝ) ^ k :=
    ((vecNorm_le_sqrt_dim_mul_norm x).trans
      (mul_le_mul_of_nonneg_left (hR x hx) (Real.sqrt_nonneg _))).trans_lt hk'
  let r : ℝ := (3 : ℝ) ^ (-gamma)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hgamma.1)
  have hs : Summable (fun i : ℕ =>
      C * (3 : ℝ) ^ (gamma * m) * ((1 + k + m.natAbs) + i) * r ^ i) := by
    have hr' : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr]
    refine (((summable_geometric_of_norm_lt_one hr').mul_left (1 + k + m.natAbs : ℝ)).add
      (summable_pow_mul_geometric_of_norm_lt_one 1 hr')).mul_left (C * (3 : ℝ) ^ (gamma * m))
      |>.congr ?_
    intro i
    simp only [pow_one]
    ring
  apply tendstoUniformlyOn_tsum_nat hs
  intro i x hx
  have h := (hbound k (m - (i : ℤ)) x (hk x hx)).1
  have he : (3 : ℝ) ^ (gamma * ((m - (i : ℤ) : ℤ) : ℝ)) = (3 : ℝ) ^ (gamma * m) * r ^ i := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have hn : ((m - (i : ℤ)).natAbs : ℝ) ≤ m.natAbs + i := by
    exact_mod_cast (Int.natAbs_sub_le m i).trans_eq (by simp)
  have hq : Real.sqrt (1 + k + (m - (i : ℤ)).natAbs) ≤ (1 + k + m.natAbs) + i := by
    refine (Real.sqrt_le_self_iff.2 (Or.inr ?_)).trans (by linarith)
    exact (le_add_of_nonneg_right (Nat.cast_nonneg k)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  rw [he] at h
  refine h.trans ?_
  calc _ ≤ C * ((1 + k + m.natAbs) + i) * ((3 : ℝ) ^ (gamma * m) * r ^ i) := by gcongr
    _ = _ := by ring

end SpontaneousStochasticity.Deductions.Results
