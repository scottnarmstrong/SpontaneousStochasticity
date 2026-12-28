module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
public import SpontaneousStochasticity.BlockExpansion.Matrix.Moments
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm

/-! # Entry bounds and the operator norm of the matrix sum -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Matrix

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open Interfaces.Dirmean Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open scoped Matrix.Norms.Elementwise

variable {F : ShellSequence d → Mat d} {C : ℝ}

theorem entry_measurable {m : MeasurableSpace (ShellSequence d)}
    (hm : @Measurable _ _ m _ F) (i j : Fin d) :
    @Measurable _ _ m _ (fun ω => F ω i j) :=
  measurable_pi_iff.mp (measurable_pi_iff.mp hm i) j

open scoped Matrix.Norms.L2Operator in
private theorem op_measurable (hm : Measurable F) :
    Measurable (fun ω => matrixOperatorNorm (F ω)) := by
  simpa only [matrixOperatorNorm_eq_l2_opNorm] using hm.norm

private theorem op_le (A : Mat d) :
    matrixOperatorNorm A ≤ ∑ i, ∑ j, |A i j| := by
  simpa only [matrixOperatorNorm_zero, _root_.Matrix.zero_apply, sub_zero, zero_add] using
    matrixOperatorNorm_le_matrixOperatorNorm_add_sum_abs_sub_entries A 0

private theorem matrix_integrable (h : ∀ i j, Integrable (fun ω => F ω i j) P.toMeasure) :
    Integrable F P.toMeasure :=
  integrable_pi_iff.mpr fun i => integrable_pi_iff.mpr (h i)

private theorem integral_entry (h : Integrable F P.toMeasure) (i j : Fin d) :
    (∫ ω, F ω ∂P.toMeasure) i j = ∫ ω, F ω i j ∂P.toMeasure := by
  let L : Mat d →L[ℝ] ℝ := {
    toFun := fun A => A i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := (continuous_apply j).comp (continuous_apply i) }
  exact (L.integral_comp_comm h).symm

/-- An entrywise second moment estimate controls the whole random matrix. -/
theorem second (hm : Measurable F) (hc : 0 ≤ C)
    (h : ∀ i j, eLpNorm (fun ω => F ω i j) 2 P.toMeasure ≤ ENNReal.ofReal C) :
    Integrable F P.toMeasure ∧
    Bound P 2 ((d : ℝ) * (d*C)) (fun ω => matrixOperatorNorm (F ω)) := by
  have hi (i j) := (memLp_iff.mpr ((h i j).trans_lt ENNReal.ofReal_lt_top)).integrable
    (by norm_num)
  refine ⟨matrix_integrable hi,by positivity,fun _ => matrixOperatorNorm_nonneg _,?_⟩
  let f (i j : Fin d) (ω : ShellSequence d) := |F ω i j|
  have hsum : eLpNorm (∑ i, ∑ j, f i j) 2 P.toMeasure ≤ ENNReal.ofReal ((d : ℝ) * (d*C)) := by
    refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    have he (i j) : eLpNorm (f i j) 2 P.toMeasure ≤ ENNReal.ofReal C :=
      (Bound.abs hc (h i j)).norm
    refine (Finset.sum_le_sum (fun i _ =>
      (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
        (Finset.sum_le_sum fun j _ => he i j))).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (eLpNorm_mono_ae_real (op_measurable hm).aestronglyMeasurable ?_).trans hsum
  exact Filter.Eventually.of_forall fun ω => by
    simp only [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _), Finset.sum_apply, f]
    exact op_le _

theorem mean_norm (hi : Integrable F P.toMeasure) (A : Mat d)
    (h : ∀ i j, |(∫ ω, F ω i j ∂P.toMeasure) - A i j| ≤ C) :
    matrixOperatorNorm ((∫ ω, F ω ∂P.toMeasure) - A) ≤ (d : ℝ) * (d*C) := by
  refine (op_le _).trans ?_
  simp only [_root_.Matrix.sub_apply, integral_entry hi]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j

/-- The expected norm of the error is bounded by the sum of the entry errors.
The deterministic matrix is measured in operator norm only once. -/
theorem expected_norm (hm : Measurable F) (A : Mat d) (hc : 0 ≤ C)
    (h : ∀ i j, eLpNorm (fun ω => F ω i j - A i j) 2 P.toMeasure ≤ ENNReal.ofReal C) :
    Integrable (fun ω => matrixOperatorNorm (F ω)) P.toMeasure ∧
    (∫ ω, matrixOperatorNorm (F ω) ∂P.toMeasure) ≤ matrixOperatorNorm A + (d : ℝ) * (d*C) := by
  have hb := (second (hm.sub (measurable_const (a := A))) hc h).2
  let f (ω : ShellSequence d) := matrixOperatorNorm (F ω - A)
  have hi : Integrable f P.toMeasure := hb.mem.integrable (by norm_num)
  have he : (∫ ω, f ω ∂P.toMeasure) ≤ (d : ℝ) * (d*C) := by
    have hh := integral_abs_le hb.pos (by norm_num) hb.norm
    simpa only [Pi.sub_apply, abs_of_nonneg (matrixOperatorNorm_nonneg _), f] using hh
  have hle (ω : ShellSequence d) : matrixOperatorNorm (F ω) ≤ matrixOperatorNorm A + f ω :=
    matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub _ _
  have hsum := (integrable_const (matrixOperatorNorm A)).add hi
  have hi' : Integrable (fun ω => matrixOperatorNorm (F ω)) P.toMeasure :=
    hsum.mono' (op_measurable hm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
      exact hle ω)
  refine ⟨hi', (integral_mono hi' hsum hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  exact add_le_add le_rfl he

end SpontaneousStochasticity.BlockExpansion.Matrix
