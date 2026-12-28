module

public import SpontaneousStochasticity.Deductions.Results.Stream
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import SpontaneousStochasticity.Model.OmegaReg.BallBounds
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # The rough and smooth series of the anchored stream -/

public section

namespace SpontaneousStochasticity.Viscous

open Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open scoped Matrix.Norms.Elementwise Topology

variable {d : ℕ} {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma)

/-- The nonpositive shells in the anchored stream. -/
@[expose] noncomputable def anchoredStream_rough : CoeffField d :=
  fun x => ∑' m : ℕ, j.1 (-(m : ℤ)) x

/-- The positive shells, with each shell anchored at the origin. -/
@[expose] noncomputable def anchoredStream_smooth : CoeffField d :=
  fun x => ∑' m : ℕ, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0)

theorem anchoredStream_eq_rough_add_smooth (x : Vec d) :
    anchoredStream hgamma j x = anchoredStream_rough j x + anchoredStream_smooth j x :=
  rfl

section

include hgamma

theorem anchoredStream_rough_tendstoLocallyUniformly :
    TendstoLocallyUniformly
      (fun N : ℕ => fun x : Vec d => ∑ m ∈ Finset.range N, j.1 (-(m : ℤ)) x)
      (anchoredStream_rough j) atTop :=
  (Deductions.Results.anchoredStream_tendstoLocallyUniformly hgamma j).1

theorem anchoredStream_smooth_tendstoLocallyUniformly :
    TendstoLocallyUniformly
      (fun N : ℕ => fun x : Vec d =>
        ∑ m ∈ Finset.range N, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0))
      (anchoredStream_smooth j) atTop :=
  (Deductions.Results.anchoredStream_tendstoLocallyUniformly hgamma j).2

theorem anchoredStream_rough_continuous : Continuous (anchoredStream_rough j) :=
  (anchoredStream_rough_tendstoLocallyUniformly hgamma j).continuous
    (Eventually.of_forall fun N => continuous_finsetSum (Finset.range N) fun m _ =>
      (j.1 (-(m : ℤ))).1.1.continuous).frequently

theorem anchoredStream_smooth_continuous : Continuous (anchoredStream_smooth j) :=
  (anchoredStream_smooth_tendstoLocallyUniformly hgamma j).continuous
    (Eventually.of_forall fun N => continuous_finsetSum (Finset.range N) fun m _ =>
      (j.1 ((m : ℤ) + 1)).1.1.continuous.sub continuous_const).frequently

theorem anchoredStream_continuous : Continuous (anchoredStream hgamma j) := by
  change Continuous (fun x => anchoredStream_rough j x + anchoredStream_smooth j x)
  exact (anchoredStream_rough_continuous hgamma j).add
    (anchoredStream_smooth_continuous hgamma j)

end

/-- Polynomial weights preserve summability of the shell majorants. -/
theorem anchoredStream_summable_shellWeight {e : ℝ} (he : e < 0) (b : ℝ) :
    Summable fun m : ℕ => (b + m) * (3 : ℝ) ^ (e * (m : ℝ)) := by
  let r : ℝ := (3 : ℝ) ^ e
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [r]; positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  refine (((summable_geometric_of_norm_lt_one hr).mul_left b).add
    (summable_pow_mul_geometric_of_norm_lt_one 1 hr)).congr ?_
  intro m
  rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3), pow_one]
  change b * r ^ m + (m : ℝ) * r ^ m = (b + m) * r ^ m
  rw [add_mul]

/-- Every compact set is contained in an open origin-centred dyadic ball. -/
theorem anchoredStream_compact_subset_dyadic (K : Set (Vec d)) (hK : IsCompact K) :
    ∃ k : ℕ, ∀ x ∈ K, vecNorm x < (2 : ℝ) ^ k := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Real.sqrt d * R) one_lt_two
  exact ⟨k, fun x hx => ((vecNorm_le_sqrt_dim_mul_norm x).trans
    (mul_le_mul_of_nonneg_left (hR x hx) (Real.sqrt_nonneg _))).trans_lt hk⟩

include hgamma

/-- The derivatives of the positive shells converge locally uniformly. -/
theorem anchoredStream_smooth_deriv_tendstoLocallyUniformly :
    TendstoLocallyUniformly
      (fun N : ℕ => fun x : Vec d =>
        ∑ m ∈ Finset.range N, (j.1 ((m : ℤ) + 1)).deriv x)
      (fun x => ∑' m : ℕ, (j.1 ((m : ℤ) + 1)).deriv x) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨k, hk⟩ := anchoredStream_compact_subset_dyadic K hK
  obtain ⟨C, hC, hbound⟩ := Model.omegaReg_value_deriv_bound j.2
  have he : gamma - 1 < 0 := by linarith only [hgamma.2]
  have : @CompleteSpace (Vec d →L[ℝ] Mat d) PseudoMetricSpace.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Vec d →L[ℝ] Mat d))
  apply tendstoUniformlyOn_tsum_nat
    ((anchoredStream_summable_shellWeight he (2 + k)).mul_left
      (C * (3 : ℝ) ^ (gamma - 1)))
  intro m x hx
  have h := (hbound k ((m : ℤ) + 1) x (hk x hx)).2
  rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by simp, Int.natAbs_natCast] at h
  push_cast at h
  refine h.trans ?_
  rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 3), mul_one]
  have hs : Real.sqrt (1 + (k : ℝ) + ((m : ℝ) + 1)) ≤ 2 + (k : ℝ) + m := by
    rw [show 1 + (k : ℝ) + ((m : ℝ) + 1) = 2 + k + m by ring]
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    exact Real.sqrt_le_self_iff.2 (Or.inr (by linarith only [hk0, hm0]))
  calc
    C * Real.sqrt (1 + (k : ℝ) + ((m : ℝ) + 1)) *
        (3 ^ ((gamma - 1) * (m : ℝ)) * 3 ^ (gamma - 1)) ≤
      C * (2 + (k : ℝ) + m) * (3 ^ ((gamma - 1) * (m : ℝ)) * 3 ^ (gamma - 1)) := by
        gcongr
    _ = _ := by ring

/-- The sum of the derivative series is the derivative of the anchored positive series. -/
theorem anchoredStream_smooth_hasFDerivAt (x : Vec d) :
    HasFDerivAt (anchoredStream_smooth j)
      (∑' m : ℕ, (j.1 ((m : ℤ) + 1)).deriv x) x := by
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn
    (f := fun N y => ∑ m ∈ Finset.range N,
      (j.1 ((m : ℤ) + 1) y - j.1 ((m : ℤ) + 1) 0)) isOpen_univ
    (anchoredStream_smooth_deriv_tendstoLocallyUniformly hgamma j).tendstoLocallyUniformlyOn ?_ ?_ (Set.mem_univ x)
  · intro N y _
    exact HasFDerivAt.fun_sum fun m _ => ((j.1 ((m : ℤ) + 1)).hasFDerivAt y).sub_const _
  · intro y hy
    exact (anchoredStream_smooth_tendstoLocallyUniformly hgamma j).tendstoLocallyUniformlyOn.tendsto_at hy

theorem anchoredStream_smooth_contDiff : ContDiff ℝ 1 (anchoredStream_smooth j) := by
  refine contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun x => ∑' m : ℕ, (j.1 ((m : ℤ) + 1)).deriv x, ?_,
      anchoredStream_smooth_hasFDerivAt hgamma j⟩
  exact (anchoredStream_smooth_deriv_tendstoLocallyUniformly hgamma j).continuous
    (Eventually.of_forall fun N => continuous_finsetSum (Finset.range N) fun m _ =>
      (j.1 ((m : ℤ) + 1)).deriv.continuous).frequently

theorem anchoredStream_smooth_contDiff_entry (i k : Fin d) :
    ContDiff ℝ 1 fun x => anchoredStream_smooth j x i k :=
  (contDiff_apply_apply ℝ ℝ i k).comp (anchoredStream_smooth_contDiff hgamma j)

omit hgamma in
private theorem transpose_eq_neg_of_limit {f : ℕ → Mat d} {a : Mat d}
    (h : Tendsto f atTop (𝓝 a)) (hf : ∀ n, matTranspose (f n) = -f n) :
    matTranspose a = -a := by
  ext i k
  have ha (p q : Fin d) : Tendsto (fun n => f n p q) atTop (𝓝 (a p q)) := by
    have hc : Continuous (fun M : Mat d => M p q) :=
      (continuous_apply q).comp (continuous_apply p)
    exact (hc.tendsto a).comp h
  have he (n : ℕ) : f n k i = -f n i k := congrFun (congrFun (hf n) i) k
  exact tendsto_nhds_unique (ha k i) ((ha i k).neg.congr fun n => (he n).symm)

theorem anchoredStream_rough_skew (x : Vec d) :
    matTranspose (anchoredStream_rough j x) = -anchoredStream_rough j x := by
  refine transpose_eq_neg_of_limit
    ((anchoredStream_rough_tendstoLocallyUniformly hgamma j).tendstoLocallyUniformlyOn.tendsto_at
      (Set.mem_univ x)) ?_
  intro N
  ext i k
  simp only [matTranspose, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sum_apply]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => ShellField.skew_entry _ _ k i

theorem anchoredStream_smooth_skew (x : Vec d) :
    matTranspose (anchoredStream_smooth j x) = -anchoredStream_smooth j x := by
  refine transpose_eq_neg_of_limit
    ((anchoredStream_smooth_tendstoLocallyUniformly hgamma j).tendstoLocallyUniformlyOn.tendsto_at
      (Set.mem_univ x)) ?_
  intro N
  ext i k
  simp only [matTranspose, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sum_apply,
    Matrix.sub_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ShellField.skew_entry _ x k i, ShellField.skew_entry _ 0 k i, neg_sub]
  ring

theorem anchoredStream_skew (x : Vec d) :
    matTranspose (anchoredStream hgamma j x) = -anchoredStream hgamma j x := by
  have hr := anchoredStream_rough_skew hgamma j x
  have hs := anchoredStream_smooth_skew hgamma j x
  rw [anchoredStream_eq_rough_add_smooth]
  change (anchoredStream_rough j x + anchoredStream_smooth j x).transpose = _
  rw [Matrix.transpose_add, show (anchoredStream_rough j x).transpose = _ from hr,
    show (anchoredStream_smooth j x).transpose = _ from hs, neg_add]

end SpontaneousStochasticity.Viscous
