module

public import SpontaneousStochasticity.Gauge.Cutoff
public import Algsuperdiff.Section5.Field.Carrier
import SpontaneousStochasticity.Model.OmegaReg.BallBounds
import SpontaneousStochasticity.Viscous.Data.Series
import Algsuperdiff.Section4.Provider.Annular.LatticeCover
import Algsuperdiff.Section5.Support.ZeroTraceSupNorm
import Algsuperdiff.Section5.Support.VecGauge

/-!
# Pointwise transfer from regular shell samples to the ABK full-tail carrier

The dyadic ball bounds imply the sharp two-sided rates on triadic cubes and
the upper gradient summability on translated cubes.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff Algsuperdiff.Section5.Field
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section5.Support
open Algsuperdiff.Section4.Support
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma : ℝ}

private theorem exit_cube_ball_bound (k₀ : ℕ)
    (hk₀ : Real.sqrt d < (2 : ℝ) ^ k₀) (ell : ℤ)
    (x : Vec d) (hx : x ∈ openCubeSet (originCube d ell)) :
    vecNorm x < (2 : ℝ) ^ (k₀ + 2 * ell.natAbs) := by
  rw [← cubeSetAt_zero_eq_openCubeSet, cubeSetAt_eq_ball, Metric.mem_ball, dist_zero_right] at hx
  have he : ell ≤ (ell.natAbs : ℤ) := Int.le_natAbs
  have hpow : (3 : ℝ) ^ ell ≤ (4 : ℝ) ^ ell.natAbs := by
    calc
      _ ≤ (3 : ℝ) ^ (ell.natAbs : ℤ) := zpow_le_zpow_right₀ (by norm_num) he
      _ ≤ _ := by rw [zpow_natCast]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hx' : ‖x‖ < (4 : ℝ) ^ ell.natAbs := by linarith only [hx, hpow, zpow_pos (by norm_num : (0 : ℝ) < 3) ell]
  calc
    vecNorm x ≤ Real.sqrt d * ‖x‖ := vecNorm_le_sqrt_dim_mul_norm x
    _ < (2 : ℝ) ^ k₀ * (4 : ℝ) ^ ell.natAbs :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hk₀.le hx' (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add, pow_mul]; norm_num

private theorem exit_cube_weight_bound (k₀ : ℕ) (ell n : ℤ) :
    Real.sqrt (1 + ((k₀ + 2 * ell.natAbs : ℕ) : ℝ) + (n.natAbs : ℝ)) ≤
      ((k₀ : ℝ) + 2) * sharpTailWeight n ell := by
  have hnonneg : 0 ≤ (1 : ℝ) + ((k₀ + 2 * ell.natAbs : ℕ) : ℝ) + (n.natAbs : ℝ) := by positivity
  calc
    _ ≤ 1 + (1 + ((k₀ + 2 * ell.natAbs : ℕ) : ℝ) + (n.natAbs : ℝ)) := by
      have h := Real.sq_sqrt hnonneg
      nlinarith only [h, sq_nonneg (Real.sqrt (1 + ((k₀ + 2 * ell.natAbs : ℕ) : ℝ) + (n.natAbs : ℝ)) - 1)]
    _ ≤ _ := by
      unfold sharpTailWeight
      push_cast
      nlinarith only [Nat.cast_nonneg (α := ℝ) k₀, Nat.cast_nonneg (α := ℝ) ell.natAbs,
        Nat.cast_nonneg (α := ℝ) n.natAbs, mul_nonneg (Nat.cast_nonneg (α := ℝ) k₀)
          (add_nonneg (Nat.cast_nonneg (α := ℝ) ell.natAbs) (Nat.cast_nonneg (α := ℝ) n.natAbs))]

private theorem exit_matrixNorm_le (A : Mat d) :
    matrixOperatorNorm A ≤ (d : ℝ) ^ 2 * ‖A‖ := by
  calc
    matrixOperatorNorm A ≤ ∑ i, ∑ k, |A i k| := by
      simpa only [matrixOperatorNorm_zero, Matrix.zero_apply, sub_zero, zero_add] using
        matrixOperatorNorm_le_matrixOperatorNorm_add_sum_abs_sub_entries A 0
    _ ≤ ∑ _i : Fin d, ∑ _k : Fin d, ‖A‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => Matrix.norm_entry_le_entrywise_sup_norm A (i := i) (j := k)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two]
      ring

private theorem exit_secondDerivativeNorm_le (H : ShellField.MatrixSecondDerivative d) :
    ShellField.matrixSecondDerivativeNorm H ≤ (d : ℝ) ^ 2 * ‖H‖ := by
  rw [ShellField.matrixSecondDerivativeNorm_le_iff]
  refine ⟨by positivity, fun v hv => (ShellField.matrixDerivativeNorm_le_sq_mul_norm _).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hv' := (ShellField.norm_vec_le_vecNorm v).trans hv
  exact (H.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv')

/-- The uniform regularity bound provides the simultaneous sharp triadic
bounds for the value and two gradient gauges. -/
theorem exit_regular_cube_gauges (j : OmegaReg d gamma) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n ell : ℤ,
      localCubeControl ell (j.1 n) ≤ B * (3 : ℝ) ^ (gamma * (n : ℝ)) * sharpTailWeight n ell ∧
      localCubeDerivNorm ell (j.1 n) ≤
        B * (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)) * sharpTailWeight n ell ∧
      localCubeSecondDerivNorm ell (j.1 n) ≤
        B * (3 : ℝ) ^ ((gamma - 2) * (n : ℝ)) * sharpTailWeight n ell := by
  obtain ⟨C, hC, hbound⟩ := Model.omegaReg_iff_bounds.1 j.2
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (Real.sqrt d) (by norm_num : (1 : ℝ) < 2)
  let B := (d : ℝ) ^ 2 * C * ((k₀ : ℝ) + 2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B, hB, fun n ell => ?_⟩
  have hh (i : ℕ) : (d : ℝ) ^ 2 * (C * Model.omegaRegWeight gamma (k₀ + 2 * ell.natAbs) n i) ≤
      B * (3 : ℝ) ^ ((gamma - (i : ℝ)) * (n : ℝ)) * sharpTailWeight n ell := by
    unfold Model.omegaRegWeight
    calc
      _ = ((d : ℝ) ^ 2 * C * (3 : ℝ) ^ ((gamma - (i : ℝ)) * (n : ℝ))) *
          Real.sqrt (1 + ((k₀ + 2 * ell.natAbs : ℕ) : ℝ) + (n.natAbs : ℝ)) := by ring
      _ ≤ ((d : ℝ) ^ 2 * C * (3 : ℝ) ^ ((gamma - (i : ℝ)) * (n : ℝ))) *
          (((k₀ : ℝ) + 2) * sharpTailWeight n ell) :=
        mul_le_mul_of_nonneg_left (exit_cube_weight_bound k₀ ell n) (by positivity)
      _ = _ := by dsimp only [B]; ring
  have hpos (i : ℕ) : 0 ≤ B * (3 : ℝ) ^ ((gamma - (i : ℝ)) * (n : ℝ)) * sharpTailWeight n ell :=
    mul_nonneg (mul_nonneg hB (by positivity)) (sharpTailWeight_pos n ell).le
  have hb (x : Vec d) (hx : x ∈ openCubeSet (originCube d ell)) :=
    hbound (k₀ + 2 * ell.natAbs) n x (exit_cube_ball_bound k₀ hk₀ ell x hx)
  refine ⟨Algsuperdiff.Section4.Provider.Annular.localCubeControl_le_of_forall ell (j.1 n)
    (by simpa only [Nat.cast_zero, sub_zero] using hpos 0) ?_, ?_, ?_⟩
  · intro x hx
    exact (exit_matrixNorm_le _).trans ((mul_le_mul_of_nonneg_left (hb x hx).1 (sq_nonneg _)).trans
      (by simpa only [Nat.cast_zero, sub_zero] using hh 0))
  · apply localCubeDerivNorm_le_of_forall ell (j.1 n) (by simpa only [Nat.cast_one] using hpos 1)
    intro x hx
    exact (ShellField.matrixDerivativeNorm_le_sq_mul_norm _).trans
      ((mul_le_mul_of_nonneg_left (hb x hx).2.1 (sq_nonneg _)).trans
      (by simpa only [Nat.cast_one] using hh 1))
  · apply localCubeSecondDerivNorm_le_of_forall ell (j.1 n) (by simpa only [Nat.cast_ofNat] using hpos 2)
    intro x hx
    exact (exit_secondDerivativeNorm_le _).trans
      ((mul_le_mul_of_nonneg_left (hb x hx).2.2 (sq_nonneg _)).trans
      (by simpa only [Nat.cast_ofNat] using hh 2))

private theorem exit_sharpTailGood {j : OmegaReg d gamma} (hg : 0 < gamma) :
    SharpTailGood gamma (Gauge.cutoffSampleOfOmegaReg hg j) := by
  obtain ⟨B, hB, h⟩ := exit_regular_cube_gauges j
  obtain ⟨C, hC⟩ := exists_nat_ge (2 * B)
  refine ⟨C, fun n ell => ?_⟩
  have hw : 0 ≤ sharpTailWeight n ell := (sharpTailWeight_pos n ell).le
  have hg1 : (3 : ℝ) ^ n * (3 : ℝ) ^ ((gamma - 2) * (n : ℝ)) =
      (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  obtain ⟨h0, h1, h2⟩ := h n ell
  constructor
  · exact h0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hB, hC] : B ≤ C) (by positivity)) hw)
  · rw [sharpGradientGauge_eq]
    change localCubeDerivNorm ell (j.1 n) + 3 ^ n * localCubeSecondDerivNorm ell (j.1 n) ≤ _
    calc
      _ ≤ B * (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)) * sharpTailWeight n ell +
          3 ^ n * (B * (3 : ℝ) ^ ((gamma - 2) * (n : ℝ)) * sharpTailWeight n ell) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = 2 * B * (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)) * sharpTailWeight n ell := by
        rw [show (3 : ℝ) ^ n * (B * 3 ^ ((gamma - 2) * (n : ℝ)) * sharpTailWeight n ell) =
          B * (3 ^ n * 3 ^ ((gamma - 2) * (n : ℝ))) * sharpTailWeight n ell by ring, hg1]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hw

private theorem exit_summable_gradient_majorant {e : ℝ} (he : e < 0) (n ell : ℤ)
    (B : ℝ) (hB : 0 ≤ B) :
    Summable fun r : ℕ => B * (3 : ℝ) ^ (e * ((n + (r : ℤ) : ℤ) : ℝ)) *
      sharpTailWeight (n + (r : ℤ)) ell := by
  let b := sharpTailWeight n ell
  have hsum := (Viscous.anchoredStream_summable_shellWeight he b).mul_left
    (B * (3 : ℝ) ^ (e * (n : ℝ)))
  refine hsum.of_nonneg_of_le (fun r => mul_nonneg (mul_nonneg hB (by positivity))
    (sharpTailWeight_pos _ _).le) fun r => ?_
  have hb : sharpTailWeight (n + (r : ℤ)) ell ≤ b + (r : ℝ) := by
    have h := Int.natAbs_add_le n (r : ℤ)
    simp only [Int.natAbs_natCast] at h
    have hr : (n + (r : ℤ)).natAbs ≤ n.natAbs + r := h
    unfold b sharpTailWeight
    push_cast
    have hr' : ((n + (r : ℤ)).natAbs : ℝ) ≤ (n.natAbs : ℝ) + (r : ℝ) := by exact_mod_cast hr
    linarith only [hr']
  have hp : (3 : ℝ) ^ (e * ((n + (r : ℤ) : ℤ) : ℝ)) =
      (3 : ℝ) ^ (e * (n : ℝ)) * (3 : ℝ) ^ (e * (r : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    push_cast
    congr 1
    ring
  rw [hp]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

private theorem exit_unsigned_upperGradBounded
    (hg : 0 < gamma ∧ gamma < 1) (j : OmegaReg d gamma) (n : ℤ)
    (y : Vec d) : UpperGradBounded n y (Gauge.cutoffSampleOfOmegaReg hg.1 j) := by
  obtain ⟨B, hB, h⟩ := exit_regular_cube_gauges (Gauge.translateOmegaReg y j)
  let a (r : ℕ) := B * (3 : ℝ) ^ ((gamma - 2) * ((n + (r : ℤ) : ℤ) : ℝ)) *
    sharpTailWeight (n + (r : ℤ)) n
  let b (r : ℕ) := B * (3 : ℝ) ^ ((gamma - 1) * ((n + (r : ℤ) : ℤ) : ℝ)) *
    sharpTailWeight (n + (r : ℤ)) n
  have ha := exit_summable_gradient_majorant (by linarith only [hg.2] : gamma - 2 < 0) n n B hB
  have hb := exit_summable_gradient_majorant (sub_neg.2 hg.2) n n B hB
  have hmaj : Summable (fun r : ℕ => a r + (3 : ℝ) ^ (-n) * b r) :=
    ha.add (hb.mul_left _)
  let f : ℕ → ℝ := fun r => shellW1InfGradNorm n (ShellField.translate y (j.1 (n + (r : ℤ))))
  have hnonneg : ∀ r, 0 ≤ f r := fun r => shellW1InfGradNorm_nonneg _ _
  have hs : Summable f := hmaj.of_nonneg_of_le hnonneg (fun r => by
    obtain ⟨_, h1, h2⟩ := h (n + (r : ℤ)) n
    change max _ _ ≤ _
    refine max_le (h2.trans (le_add_of_nonneg_right ?_))
      ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_add_of_nonneg_left ?_))
    · exact mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg hB (by positivity)) (sharpTailWeight_pos _ _).le)
    · exact mul_nonneg (mul_nonneg hB (by positivity)) (sharpTailWeight_pos _ _).le)
  obtain ⟨C, hC⟩ := exists_nat_ge (∑' r, f r)
  refine ⟨C, fun q => ?_⟩
  exact (Summable.sum_le_tsum _ (fun r _ => hnonneg r) hs).trans hC

/-- The ABK full-tail condition holds pointwise on the paper's regularity event. -/
theorem exit_fullTailGood (hg : 0 < gamma ∧ gamma < 1) (j : OmegaReg d gamma) :
    FullTailGood gamma (Gauge.cutoffSampleOfOmegaReg hg.1 j) :=
  ⟨Gauge.lowerTailGood_of_omegaReg hg.1 j, exit_sharpTailGood hg.1,
    fun n y => exit_unsigned_upperGradBounded hg j n (ratPoint y)⟩

/-- View any regular sample on the ABK full-tail carrier. -/
@[expose] def exitFullSampleOfOmegaReg
    (hg : 0 < gamma ∧ gamma < 1) (j : OmegaReg d gamma) : FullSample d gamma :=
  ⟨Gauge.cutoffSampleOfOmegaReg hg.1 j, exit_fullTailGood hg j⟩

end SpontaneousStochasticity.Goodexit
