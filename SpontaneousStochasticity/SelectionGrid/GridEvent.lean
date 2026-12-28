module

public import SpontaneousStochasticity.Interfaces.Gridselect
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval

/-! # Summability of the failures on the expanding exit grids -/

public section

namespace SpontaneousStochasticity.SelectionGrid

open Algsuperdiff.Frozen.Assumptions Filter Homogenization Interfaces.Gridselect MeasureTheory Set
open scoped ENNReal

private noncomputable def gridIndex {d : ℕ} {m : ℤ} {R : ℕ+}
    (z : limitExitGrid d m R) (i : Fin d) : ℤ :=
  Classical.choose (z.2.1 i)

private theorem gridIndex_spec {d : ℕ} {m : ℤ} {R : ℕ+}
    (z : limitExitGrid d m R) (i : Fin d) :
    z.1 i = (3 : ℝ) ^ (m - 2) * (gridIndex z i : ℝ) :=
  Classical.choose_spec (z.2.1 i)

private theorem gridIndex_bound {d : ℕ} {m : ℤ} {R : ℕ+}
    (z : limitExitGrid d m R) (i : Fin d) :
    gridIndex z i ∈ Finset.Icc (-(3 : ℤ) ^ (R.val + 2 * m.natAbs + 2))
                              ((3 : ℤ) ^ (R.val + 2 * m.natAbs + 2)) := by
  let N := R.val + 2 * m.natAbs + 2
  have hm : -((m.natAbs : ℕ) : ℤ) ≤ m := by omega
  have he : (R.val : ℤ) + m.natAbs ≤ (N : ℤ) + (m - 2) := by
    dsimp [N]
    omega
  have hp : (3 : ℝ) ^ ((R.val : ℤ) + m.natAbs) ≤
      (3 : ℝ) ^ N * (3 : ℝ) ^ (m - 2) := by
    rw [← zpow_natCast (3 : ℝ) N, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) he
  have hz := z.2.2 i (mem_univ i)
  simp only [mem_Ioo, Pi.zero_apply, zero_sub, zero_add] at hz
  have hr : (0 : ℝ) < 3 ^ ((R.val : ℤ) + m.natAbs) := by positivity
  rw [gridIndex_spec z i] at hz
  have hs : (0 : ℝ) < 3 ^ (m - 2) := by positivity
  have hlo : -(3 : ℝ) ^ N ≤ (gridIndex z i : ℝ) := by
    apply le_of_mul_le_mul_left _ hs
    rw [mul_neg]
    linarith only [hz.1, hp, hr]
  have hhi : (gridIndex z i : ℝ) ≤ (3 : ℝ) ^ N := by
    apply le_of_mul_le_mul_left _ hs
    rw [mul_comm ((3 : ℝ) ^ (m - 2)) ((3 : ℝ) ^ N)]
    linarith only [hz.2, hp, hr]
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private noncomputable def gridEmbedding {d : ℕ} (m : ℤ) (R : ℕ+) :
    limitExitGrid d m R ↪
      (Fin d → ↥(Finset.Icc (-(3 : ℤ) ^ (R.val + 2 * m.natAbs + 2))
                              ((3 : ℤ) ^ (R.val + 2 * m.natAbs + 2)))) where
  toFun z i := ⟨gridIndex z i, gridIndex_bound z i⟩
  inj' := by
    intro z w h
    apply Subtype.ext
    funext i
    rw [gridIndex_spec z i, gridIndex_spec w i]
    exact congrArg (fun n : ℤ => (3 : ℝ) ^ (m - 2) * (n : ℝ))
      (congrArg Subtype.val (congrFun h i))

private theorem gridUnion_bound {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    (m : ℤ) (R : ℕ+) (F : limitExitGrid d m R → Set (ShellSequence d)) (e : ℝ≥0∞)
    (hF : ∀ z, P.toMeasure (F z) ≤ e) :
    P.toMeasure (⋃ z, F z) ≤ ((3 : ℝ≥0∞) ^ (d * (R.val + 2 * m.natAbs + 3))) * e := by
  classical
  let N := R.val + 2 * m.natAbs + 2
  let : Fintype (limitExitGrid d m R) := Fintype.ofInjective _ (gridEmbedding (d := d) m R).injective
  have hc : (Finset.Icc (-(3 : ℤ) ^ N) ((3 : ℤ) ^ N)).card ≤ 3 ^ (N + 1) := by
    have hh : (1 : ℤ) ≤ (3 : ℤ) ^ N := one_le_pow₀ (by norm_num)
    have hcard := Int.card_Icc_of_le (a := -(3 : ℤ) ^ N) (b := (3 : ℤ) ^ N) (by omega)
    rw [← Nat.cast_le (α := ℤ), hcard, Nat.cast_pow, Nat.cast_ofNat, pow_succ (3 : ℤ) N]
    omega
  have hcard : Fintype.card (limitExitGrid d m R) ≤ 3 ^ (d * (N + 1)) := by
    refine (Fintype.card_le_of_injective _ (gridEmbedding (d := d) m R).injective).trans ?_
    change Fintype.card (Fin d → ↥(Finset.Icc (-(3 : ℤ) ^ N) ((3 : ℤ) ^ N))) ≤ _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hc _
  refine (measure_iUnion_le F).trans ((ENNReal.tsum_le_tsum hF).trans ?_)
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul' (by exact_mod_cast hcard) le_rfl

private theorem gridExponential_bound (d : ℕ) (R : ℕ+) (n : ℕ) :
    (3 : ℝ≥0∞) ^ (d * (R.val + 2 * n + 3)) *
        ENNReal.ofReal (Real.exp (-(8 * d * n : ℝ))) ≤
      (3 : ℝ≥0∞) ^ (d * (R.val + 3)) *
        ENNReal.ofReal (Real.exp (-(4 * d : ℝ))) ^ n := by
  have hsplit : d * (R.val + 2 * n + 3) = d * (R.val + 3) + d * (2 * n) := by ring
  rw [hsplit, pow_add, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_nat_mul, ← Real.exp_add,
    ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ (d : ℝ) * (2 * (n : ℝ)) by positivity)]

private theorem gridScaleSum_lt_top {d : ℕ} (hd : 2 ≤ d) (R : ℕ+) :
    (∑' m : {m : ℤ // m ≠ 0}, (3 : ℝ≥0∞) ^ (d * (R.val + 3)) *
        ENNReal.ofReal (Real.exp (-(4 * d : ℝ))) ^ m.1.natAbs) < ∞ := by
  let e (m : {m : ℤ // m ≠ 0}) : ℕ × Bool := (m.1.natAbs, decide (0 ≤ m.1))
  have he : Function.Injective e := by
    intro a b hab
    have hn := congrArg Prod.fst hab
    have hs := congrArg Prod.snd hab
    change a.1.natAbs = b.1.natAbs at hn
    change decide (0 ≤ a.1) = decide (0 ≤ b.1) at hs
    apply Subtype.ext
    by_cases ha : 0 ≤ a.1 <;> by_cases hb : 0 ≤ b.1
    · omega
    · simp [ha, hb] at hs
    · simp [ha, hb] at hs
    · omega
  let C : ℝ≥0∞ := (3 : ℝ≥0∞) ^ (d * (R.val + 3))
  let r := ENNReal.ofReal (Real.exp (-(4 * d : ℝ)))
  have hr : r < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hc : C ≠ ∞ := by dsimp [C]; finiteness
  refine (ENNReal.tsum_comp_le_tsum_of_injective he
    (fun p => C * r ^ p.1)).trans_lt ?_
  rw [ENNReal.tsum_prod (f := fun n (_ : Bool) => C * r ^ n)]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
    ← mul_assoc, ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hc.lt_top)
    (tsum_geometric_lt_top.mpr hr)

/-- Borel–Cantelli gives an eventual simultaneous grid event for every grid radius. -/
theorem selectionGridEventStmt_cond : selectionGridEventStmt := by
  classical
  intro d hd P k A hA
  let F (R : ℕ+) (m : {m : ℤ // m ≠ 0}) :=
    ⋂ z : limitExitGrid d m.1 R, A m.1 (limitGridInnerScale m.1 (k m)) z.1
  have hF (R : ℕ+) (m : {m : ℤ // m ≠ 0}) : MeasurableSet (F R m) := by
    let : Fintype (limitExitGrid d m.1 R) :=
      Fintype.ofInjective _ (gridEmbedding (d := d) m.1 R).injective
    exact MeasurableSet.iInter fun z => (hA m R z.1 z.2).1
  have hset : omegaEx k A = ⋂ R : ℕ+, ⋃ M : ℕ+,
      ⋂ m : {m : ℤ // m ≠ 0}, ⋂ _ : M.val ≤ m.1.natAbs, F R m := by
    ext j
    simp only [omegaEx, F, mem_ofPred_eq, mem_iInter, mem_iUnion, Subtype.forall]
  have hmeas : MeasurableSet (omegaEx k A) := by
    rw [hset]
    exact MeasurableSet.iInter fun R => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => hF R m
  refine ⟨hmeas, (mem_ae_iff_prob_eq_one hmeas).mp ?_⟩
  change ∀ᵐ j ∂P.toMeasure, j ∈ omegaEx k A
  simp only [hset, mem_iInter, mem_iUnion]
  rw [ae_all_iff]
  intro R
  have hs : (∑' m : {m : ℤ // m ≠ 0}, P.toMeasure (F R m)ᶜ) ≠ ∞ := by
    refine ne_of_lt ((ENNReal.tsum_le_tsum fun m => ?_).trans_lt (gridScaleSum_lt_top hd R))
    simp only [F, compl_iInter]
    exact (gridUnion_bound P m.1 R _ _ (fun z => (hA m R z.1 z.2).2)).trans
      (gridExponential_bound d R m.1.natAbs)
  filter_upwards [ae_finite_setOfPred_mem hs] with j hj
  let S := {m : {m : ℤ // m ≠ 0} | j ∈ (F R m)ᶜ}
  obtain ⟨N, hN⟩ := (hj.image (fun m => m.1.natAbs)).bddAbove
  refine ⟨⟨N + 1, Nat.succ_pos N⟩, ?_⟩
  intro m hm
  by_contra hbad
  have hle : m.1.natAbs ≤ N := hN (mem_image_of_mem (fun m => m.1.natAbs) (show m ∈ S from hbad))
  change N + 1 ≤ m.1.natAbs at hm
  omega

end SpontaneousStochasticity.SelectionGrid
