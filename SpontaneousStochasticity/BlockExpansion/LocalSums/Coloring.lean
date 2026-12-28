module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SpontaneousStochasticity.BlockExpansion.LocalSums.Independent
import Mathlib.Analysis.Real.Sqrt

/-! # Summing independent color classes

Minkowski's inequality combines the classes without any assumption about
dependence across colors. Cauchy–Schwarz then only counts the colors and
the points, including when some of the classes are empty.
-/

public section

namespace SpontaneousStochasticity.BlockExpansion.LocalSums

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {ι κ Ω : Type*} [Fintype κ] [DecidableEq κ]

private lemma sqrt_card_sum_le (S : Finset ι) (color : ι → κ) :
    ∑ c, Real.sqrt (S.filter fun i => color i = c).card ≤
      Real.sqrt (Fintype.card κ) * Real.sqrt S.card := by
  have hc : ∑ c, ((S.filter fun i => color i = c).card : ℝ) = S.card := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := color)
        (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℝ))
  simpa only [Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, hc] using
    Real.sum_sqrt_mul_sqrt_le (f := fun _ : κ => (1 : ℝ))
      (g := fun c => ((S.filter fun i => color i = c).card : ℝ))
      Finset.univ (fun _ => zero_le_one) (fun _ => Nat.cast_nonneg _)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The estimate in Lemma 5.2 for an arbitrary finite coloring with joint
independence inside each color class. -/
theorem colored_sum_le (S : Finset ι) (color : ι → κ) {p : ℝ≥0∞} (hp : p = 2 ∨ p = 4)
    (Y : ι → Ω → ℝ) (hY : ∀ i ∈ S, MemLp (Y i) p μ)
    (hind : ∀ c, iIndepFun (fun i : ↥(S.filter fun i => color i = c) => Y i.val) μ) :
    eLpNorm (fun ω => ∑ i ∈ S, (Y i ω - ∫ ξ, Y i ξ ∂μ)) p μ ≤
      ENNReal.ofReal (3 * Real.sqrt (Fintype.card κ) * Real.sqrt S.card) *
        S.sup (fun i => eLpNorm (Y i) p μ) := by
  let M := S.sup fun i => eLpNorm (Y i) p μ
  have hM : M < ∞ := (Finset.sup_lt_iff bot_lt_top).mpr fun i hi => (hY i hi).eLpNorm_lt_top
  have hb (i : ι) (hi : i ∈ S) : lpNorm (Y i) p μ ≤ M.toReal :=
    ENNReal.toReal_mono hM.ne (Finset.le_sup (f := fun j => eLpNorm (Y j) p μ) hi)
  let Z (i : ι) (ω : Ω) := Y i ω - ∫ ξ, Y i ξ ∂μ
  let T (c : κ) := S.filter fun i => color i = c
  let F (c : κ) := ∑ i ∈ T c, Z i
  have hsub (c : κ) : T c ⊆ S := Finset.filter_subset _ _
  have hF (c : κ) : MemLp (F c) p μ :=
    memLp_finsetSum' (T c) fun i hi => (hY i (hsub c hi)).sub (memLp_const _)
  have hbound (c : κ) : lpNorm (F c) p μ ≤ 3 * Real.sqrt (T c).card * M.toReal := by
    have h := independent_sum_le hp (hind c)
      (fun i => hY i.val (hsub c i.property)) ENNReal.toReal_nonneg
      (fun i => hb i.val (hsub c i.property)) Finset.univ
    rw [Finset.sum_coe_sort (T c) Z, Finset.card_univ, Fintype.card_coe] at h
    exact h
  have hsplit : (fun ω => ∑ i ∈ S, (Y i ω - ∫ ξ, Y i ξ ∂μ)) = ∑ c, F c := by
    rw [show (∑ c, F c) = ∑ i ∈ S, Z i from
      Finset.sum_fiberwise_of_maps_to (g := color) (fun _ _ => Finset.mem_univ _) Z]
    funext ω
    rw [Finset.sum_apply]
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hsum := memLp_finsetSum' Finset.univ fun c _ => hF c
  rw [hsplit, ← ofReal_lpNorm hsum]
  refine le_trans (b := ENNReal.ofReal (3 * Real.sqrt (Fintype.card κ) * Real.sqrt S.card *
    M.toReal)) (ENNReal.ofReal_le_ofReal ?_) (le_of_eq ?_)
  · calc
      _ ≤ ∑ c, lpNorm (F c) p μ := lpNorm_sum_le (fun c _ => hF c) hp1
      _ ≤ ∑ c, 3 * Real.sqrt (T c).card * M.toReal := Finset.sum_le_sum fun c _ => hbound c
      _ = 3 * (∑ c, Real.sqrt (T c).card) * M.toReal := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 3 * (Real.sqrt (Fintype.card κ) * Real.sqrt S.card) * M.toReal :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sqrt_card_sum_le S color) (by norm_num))
          ENNReal.toReal_nonneg
      _ = _ := by rw [← mul_assoc]
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hM.ne]

end SpontaneousStochasticity.BlockExpansion.LocalSums
