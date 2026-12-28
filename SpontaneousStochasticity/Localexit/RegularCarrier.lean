module

public import SpontaneousStochasticity.Statements.Defs.OmegaReg
public import Algsuperdiff.Section5.Field.Carrier
import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Model.OmegaReg.BallBounds
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration
import Algsuperdiff.Section4.Provider.Annular.LatticeCover
import Algsuperdiff.Section5.Field.TailGauge
import Algsuperdiff.Section5.Support.ZeroTraceSupNorm
import Algsuperdiff.Section5.Support.VecGauge

/-! # Every regular sample admits the deterministic ABK full-tail carrier -/

public section

namespace SpontaneousStochasticity.Localexit

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Field Algsuperdiff.Section5.Support
open SpontaneousStochasticity.Model SpontaneousStochasticity.Gauge
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma : ℝ}

private theorem localexit_x_norm_lt_dyadic (N : ℕ) (hN : Real.sqrt d < (2 : ℝ) ^ N)
    (ell : ℤ) {x : Vec d} (hx : x ∈ openCubeSet (originCube d ell)) :
    vecNorm x < (2 : ℝ) ^ (N + 2 * ell.natAbs) := by
  have hx' : x ∈ cubeSetAt (0 : Vec d) ell := (cubeSetAt_zero_eq_openCubeSet ell).symm ▸ hx
  rw [cubeSetAt_eq_ball, Metric.mem_ball, dist_zero_right] at hx'
  have h3 : (3 : ℝ) ^ ell ≤ 4 ^ ell.natAbs := by
    refine (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) Int.le_natAbs).trans ?_
    rw [zpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hx₀ : ‖x‖ ≤ (4 : ℝ) ^ ell.natAbs := by
    refine hx'.le.trans ((mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) ?_).trans ?_)
    · exact zpow_nonneg (by norm_num) _
    · rwa [one_mul]
  calc
    vecNorm x ≤ Real.sqrt d * ‖x‖ := vecNorm_le_sqrt_dim_mul_norm x
    _ ≤ Real.sqrt d * (4 : ℝ) ^ ell.natAbs := mul_le_mul_of_nonneg_left hx₀ (Real.sqrt_nonneg _)
    _ < (2 : ℝ) ^ N * (4 : ℝ) ^ ell.natAbs :=
      mul_lt_mul_of_pos_right hN (pow_pos (by norm_num) _)
    _ = _ := by rw [pow_add, pow_mul]; norm_num

private theorem localexit_matrixNorm (a : Mat d) :
    matrixOperatorNorm a ≤ (d : ℝ) ^ 2 * ‖a‖ := by
  refine (matrixOperatorNorm_le_sum_univ_abs_entry a).trans ?_
  calc
    _ ≤ ∑ _p : Fin d × Fin d, ‖a‖ :=
      Finset.sum_le_sum fun p _ => by
        simpa only [Real.norm_eq_abs] using
          Matrix.norm_entry_le_entrywise_sup_norm (A := a) (i := p.1) (j := p.2)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul, pow_two]

private theorem localexit_secondNorm (a : ShellField.MatrixSecondDerivative d) :
    ShellField.matrixSecondDerivativeNorm a ≤ (d : ℝ) ^ 2 * ‖a‖ := by
  apply csSup_le (show (ShellField.matrixSecondDerivativeNormValueSet a).Nonempty from
    ⟨0, none, rfl⟩)
  rintro _ ⟨u, rfl⟩
  cases u with
  | none => exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
  | some u =>
    exact (ShellField.matrixDerivativeNorm_le_sq_mul_norm _).trans
      (mul_le_mul_of_nonneg_left ((a.le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) ((ShellField.norm_vec_le_vecNorm _).trans u.2)))
        (sq_nonneg _))

private theorem localexit_regular_shellBounds (j : OmegaReg d gamma) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ell n : ℤ),
      localCubeControl ell (j.1 n) ≤
          C * (3 : ℝ) ^ (gamma * (n : ℝ)) * sharpTailWeight n ell ∧
        localCubeDerivNorm ell (j.1 n) ≤
          C * (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)) * sharpTailWeight n ell ∧
        localCubeSecondDerivNorm ell (j.1 n) ≤
          C * (3 : ℝ) ^ ((gamma - 2) * (n : ℝ)) * sharpTailWeight n ell := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Real.sqrt (d : ℝ)) one_lt_two
  obtain ⟨A, hA, hbound⟩ := omegaReg_iff_bounds.mp j.2
  let C := (d : ℝ) ^ 2 * A * ((N : ℝ) + 2)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (sq_nonneg _) hA) (by positivity)
  refine ⟨C, hC, fun ell n => ?_⟩
  let k := N + 2 * ell.natAbs
  have hsqrt : Real.sqrt (1 + (k : ℝ) + n.natAbs) ≤
      ((N : ℝ) + 2) * sharpTailWeight n ell := by
    have hn : 0 ≤ (n.natAbs : ℝ) := Nat.cast_nonneg _
    have hl : 0 ≤ (ell.natAbs : ℝ) := Nat.cast_nonneg _
    have hNn : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hb : (1 : ℝ) ≤ 1 + (k : ℝ) + n.natAbs := by linarith only [hk0, hn]
    refine (Real.sqrt_le_self_iff.mpr (Or.inr hb)).trans ?_
    dsimp only [k, sharpTailWeight]
    push_cast
    nlinarith only [hn, hl, hNn, mul_nonneg hn hNn, mul_nonneg hl hNn]
  have hsize (i : ℕ) : (d : ℝ) ^ 2 * (A * omegaRegWeight gamma k n i) ≤
      C * (3 : ℝ) ^ ((gamma - (i : ℝ)) * (n : ℝ)) * sharpTailWeight n ell := by
    unfold omegaRegWeight C
    calc
      _ ≤ (d : ℝ) ^ 2 * (A * (((N : ℝ) + 2) * sharpTailWeight n ell) *
          (3 : ℝ) ^ ((gamma - (i : ℝ)) * (n : ℝ))) := by
        rw [mul_assoc A]; gcongr
      _ = _ := by ring
  have hpos (p : ℝ) : 0 ≤ C * (3 : ℝ) ^ p * sharpTailWeight n ell :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)) (sharpTailWeight_pos _ _).le
  refine ⟨?_, ?_, ?_⟩
  · refine Algsuperdiff.Section4.Provider.Annular.localCubeControl_le_of_forall _ _
      (hpos _) ?_
    intro x hx
    have hxk := localexit_x_norm_lt_dyadic N hN ell hx
    have he := (localexit_matrixNorm _).trans (mul_le_mul_of_nonneg_left
      (hbound k n x hxk).1 (sq_nonneg (d : ℝ)))
    exact he.trans (by simpa only [Nat.cast_zero, sub_zero] using hsize 0)
  · apply localCubeDerivNorm_le_of_forall _ _ (hpos _)
    intro x hx
    have hxk := localexit_x_norm_lt_dyadic N hN ell hx
    exact (ShellField.matrixDerivativeNorm_le_sq_mul_norm _).trans
      ((mul_le_mul_of_nonneg_left (hbound k n x hxk).2.1 (sq_nonneg _)).trans
        (by simpa only [Nat.cast_one] using hsize 1))
  · apply localCubeSecondDerivNorm_le_of_forall _ _ (hpos _)
    intro x hx
    have hxk := localexit_x_norm_lt_dyadic N hN ell hx
    exact (localexit_secondNorm _).trans
      ((mul_le_mul_of_nonneg_left (hbound k n x hxk).2.2 (sq_nonneg _)).trans
        (by simpa only [Nat.cast_ofNat] using hsize 2))

private theorem localexit_regular_sharp (hg : 0 < gamma) (j : OmegaReg d gamma) :
    SharpTailGood gamma (cutoffSampleOfOmegaReg hg j) := by
  obtain ⟨C, hC, h⟩ := localexit_regular_shellBounds j
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * C)
  refine ⟨N, fun n ell => ?_⟩
  let W := sharpTailWeight n ell
  have hW : 0 ≤ W := (sharpTailWeight_pos _ _).le
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hcN : C ≤ (N : ℝ) := (by linarith only [hC] : C ≤ 2 * C).trans hN
  obtain ⟨hv, hD, hH⟩ := h ell n
  constructor
  · exact hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcN (Real.rpow_nonneg h3.le _)) hW)
  · rw [sharpGradientGauge_eq]
    change localCubeDerivNorm ell (j.1 n) + (3 : ℝ) ^ n * localCubeSecondDerivNorm ell (j.1 n) ≤ _
    have hr : (3 : ℝ) ^ n * (C * (3 : ℝ) ^ ((gamma - 2) * (n : ℝ)) * W) =
        C * (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)) * W := by
      rw [← Real.rpow_intCast 3 n, show ∀ a b c w : ℝ, a * (b * c * w) = b * (a * c) * w
        by intros; ring, ← Real.rpow_add h3]
      rw [show (n : ℝ) + (gamma - 2) * (n : ℝ) = (gamma - 1) * (n : ℝ) by ring]
    calc
      _ ≤ C * (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)) * W +
            (3 : ℝ) ^ n * (C * (3 : ℝ) ^ ((gamma - 2) * (n : ℝ)) * W) :=
        add_le_add hD (mul_le_mul_of_nonneg_left hH (zpow_nonneg h3.le _))
      _ = (2 * C) * (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)) * W := by rw [hr]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN
        (Real.rpow_nonneg h3.le _)) hW

private theorem localexit_regular_summable {α C : ℝ} (hα : α < 0) (hC : 0 ≤ C)
    (n : ℤ) {F : ℕ → ℝ} (hF : ∀ r, 0 ≤ F r)
    (h : ∀ r : ℕ, F r ≤ C * (3 : ℝ) ^ (α * ((n + (r : ℤ) : ℤ) : ℝ)) *
      sharpTailWeight (n + (r : ℤ)) n) :
    Summable F := by
  let b := (2 : ℝ) + (n.natAbs : ℝ) + n.natAbs
  have hw := (Viscous.anchoredStream_summable_shellWeight hα b).mul_left
    (C * (3 : ℝ) ^ (α * (n : ℝ)))
  refine hw.of_norm_bounded fun r => ?_
  have hwle : sharpTailWeight (n + (r : ℤ)) n ≤ b + (r : ℝ) := by
    have hh : ((n + (r : ℤ)).natAbs : ℝ) ≤ (n.natAbs : ℝ) + (r : ℝ) := by
      exact_mod_cast (Int.natAbs_add_le n (r : ℤ))
    unfold b sharpTailWeight
    push_cast
    linarith only [hh]
  rw [Real.norm_eq_abs, abs_of_nonneg (hF r)]
  refine (h r).trans ?_
  rw [Int.cast_add, Int.cast_natCast, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  calc
    _ ≤ C * ((3 : ℝ) ^ (α * (n : ℝ)) * (3 : ℝ) ^ (α * (r : ℝ))) * (b + (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hwle (by positivity)
    _ = _ := by ring

private theorem localexit_regular_upper (hg : 0 < gamma) (hg₁ : gamma < 1)
    (j : OmegaReg d gamma) (n : ℤ) (y : Vec d) :
    UpperGradBounded n y (cutoffSampleOfOmegaReg hg j) := by
  let j' := translateOmegaReg y j
  obtain ⟨C, hC, h⟩ := localexit_regular_shellBounds j'
  let J (r : ℕ) := j'.1 (n + (r : ℤ))
  have h1 : Summable (fun r : ℕ => localCubeDerivNorm n (J r)) :=
    localexit_regular_summable (show gamma - 1 < 0 from sub_neg.mpr hg₁) hC n
      (fun r => localCubeDerivNorm_nonneg _ _) (fun r => (h n (n + (r : ℤ))).2.1)
  have h2 : Summable (fun r : ℕ => localCubeSecondDerivNorm n (J r)) :=
    localexit_regular_summable (show gamma - 2 < 0 by linarith only [hg₁]) hC n
      (fun r => localCubeSecondDerivNorm_nonneg _ _) (fun r => (h n (n + (r : ℤ))).2.2)
  let F (r : ℕ) := shellW1InfGradNorm n (J r)
  have hF0 (r : ℕ) : 0 ≤ F r := shellW1InfGradNorm_nonneg _ _
  have hF : Summable F := by
    refine (h2.add (h1.mul_left ((3 : ℝ) ^ (-n)))).of_norm_bounded fun r => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 r)]
    unfold F shellW1InfGradNorm
    exact max_le (le_add_of_nonneg_right
      (mul_nonneg (zpow_nonneg (by norm_num) _) (localCubeDerivNorm_nonneg _ _)))
      (le_add_of_nonneg_left (localCubeSecondDerivNorm_nonneg _ _))
  obtain ⟨N, hN⟩ := exists_nat_ge (∑' r, F r)
  exact ⟨N, fun q => (hF.sum_le_tsum (Finset.range q) fun r _ => hF0 r).trans hN⟩

/-- The extra deterministic bounds on the ABK full-tail carrier follow
pointwise from the regular event. -/
def localexitFullSample (hg : 0 < gamma) (hg₁ : gamma < 1) (j : OmegaReg d gamma) :
    FullSample d gamma :=
  ⟨cutoffSampleOfOmegaReg hg j, (cutoffSampleOfOmegaReg hg j).2,
    localexit_regular_sharp hg j, fun n y => localexit_regular_upper hg hg₁ j n (ratPoint y)⟩

theorem localexitFullSample_val (hg : 0 < gamma) (hg₁ : gamma < 1) (j : OmegaReg d gamma) :
    (localexitFullSample hg hg₁ j).1.1 = j.1 := by
  unfold localexitFullSample
  rfl

end SpontaneousStochasticity.Localexit
