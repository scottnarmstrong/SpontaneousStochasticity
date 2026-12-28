module

public import SpontaneousStochasticity.Tight.GridSelection
public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # The time-grid estimate from deterministic-time Markov restart -/

public section

namespace SpontaneousStochasticity.Tight

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private theorem tight_restart_measure_le {d : ℕ} {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    (x : Vec d) (t : ℝ≥0) (S B : Set (ContinuousPath (Vec d)))
    (hS : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) t] S)
    (hB : MeasurableSet B) {p : ℝ≥0∞}
    (hp : ∀ w ∈ S, (L (w t)).toMeasure B ≤ p) :
    (L x).toMeasure (S ∩ ContinuousPath.shift t ⁻¹' B) ≤ p * (L x).toMeasure S := by
  let μ := (L x).toMeasure
  have hτ : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := Vec d))
      (fun _ => (t : WithTop ℝ≥0)) := isStoppingTime_const _ _
  have hS' : MeasurableSet[hτ.measurableSpace] S := by
    rwa [IsStoppingTime.measurableSpace_const]
  have hmap : (μ.restrict S).map (ContinuousPath.shift t) =
      (μ.restrict S).bind (fun w => (L (w t)).toMeasure) := by
    simpa only [WithTop.coe_lt_top, ofPred_true, inter_univ, WithTop.untopD_coe] using
      hM.2.2.2.2 x _ hτ S hS'
  have hσ : Measurable (ContinuousPath.shift (alpha := Vec d) t) :=
    ContinuousPath.continuous_shift.measurable.comp (measurable_const.prodMk measurable_id)
  have hSm : MeasurableSet S := ContinuousPath.canonicalFiltration.le _ S hS
  have hLm : Measurable (fun w : ContinuousPath (Vec d) => (L (w t)).toMeasure) :=
    measurable_subtype_coe.comp (hM.1.comp (continuous_eval_const t).measurable)
  calc
    _ = (μ.restrict S) (ContinuousPath.shift t ⁻¹' B) := by
      rw [Measure.restrict_apply (hσ hB), inter_comm]
    _ = ((μ.restrict S).map (ContinuousPath.shift t)) B := (Measure.map_apply hσ hB).symm
    _ = ∫⁻ w, (L (w t)).toMeasure B ∂μ.restrict S := by
      rw [hmap, Measure.bind_apply hB hLm.aemeasurable]
    _ ≤ ∫⁻ _w, p ∂μ.restrict S := lintegral_mono_ae ((ae_restrict_mem hSm).mono hp)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

/-- At one grid time the probability of a rapid exit from the selected cube
is bounded by the common bound for starts in the inner cubes. -/
private theorem tight_selected_exit_measure {d : ℕ} {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    (x : Vec d) (m R : ℤ) (hmR : m ≤ R) (a t : ℝ≥0) {p : ℝ≥0∞}
    (hp : ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) ∩ openCube 0 ((3 : ℝ) ^ (R + 1)),
      ∀ y ∈ openCube z ((3 : ℝ) ^ (m - 1)),
        (L y).toMeasure {w | ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} ≤ p) :
    (L x).toMeasure {w | w a ∈ openCube 0 ((3 : ℝ) ^ R) ∧
        ContinuousPath.exitTime (openCube (tightGridCenter m (w a)) ((3 : ℝ) ^ m))
          (ContinuousPath.shift a w) ≤ (t : ℝ≥0∞)} ≤ p := by
  classical
  let μ := (L x).toMeasure
  let Z := triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) ∩ openCube 0 ((3 : ℝ) ^ (R + 1))
  let : Fintype Z := (tight_lattice_inter_cube_finite (by positivity) _).fintype
  let B (z : Z) := {w : ContinuousPath (Vec d) |
    ContinuousPath.exitTime (openCube (z : Vec d) ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)}
  let S (z : Z) := {w : ContinuousPath (Vec d) |
    w a ∈ openCube 0 ((3 : ℝ) ^ R) ∧ tightGridCenter m (w a) = (z : Vec d)}
  have hOpen (z : Vec d) (r : ℝ) (hr : 0 < r) : IsOpen (openCube z r) := by
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall _ hr]
    exact Metric.isOpen_ball
  have hS (z : Z) : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) a] (S z) := by
    have h := ContinuousPath.measurable_coordinateProcess_canonicalFiltration (alpha := Vec d) a
    exact (h (hOpen 0 _ (by positivity)).measurableSet).inter
      ((tightGridCenter_measurable m).comp h (measurableSet_singleton _))
  have hSm (z : Z) : MeasurableSet (S z) := ContinuousPath.canonicalFiltration.le _ _ (hS z)
  have hB (z : Z) : MeasurableSet (B z) :=
    measurableSet_le (ContinuousPath.measurable_exitTime _ (hOpen _ _ (by positivity))) measurable_const
  have hdisj : Pairwise (fun z z' : Z => Disjoint (S z) (S z')) := by
    intro z z' hzz'
    apply disjoint_left.mpr
    intro w hw hw'
    exact hzz' (Subtype.ext (hw.2.symm.trans hw'.2))
  have hpart : {w | w a ∈ openCube 0 ((3 : ℝ) ^ R) ∧
        ContinuousPath.exitTime (openCube (tightGridCenter m (w a)) ((3 : ℝ) ^ m))
          (ContinuousPath.shift a w) ≤ (t : ℝ≥0∞)} =
        ⋃ z : Z, S z ∩ ContinuousPath.shift a ⁻¹' B z := by
    ext w
    constructor
    · intro hw
      let z : Z := ⟨tightGridCenter m (w a), (tight_grid_center_mem m R hmR hw.1).1⟩
      exact mem_iUnion.mpr ⟨z, ⟨hw.1, rfl⟩, hw.2⟩
    · intro hw
      obtain ⟨z, hz, hout⟩ := mem_iUnion.mp hw
      exact ⟨hz.1, by simpa only [mem_preimage, B, ← hz.2, mem_ofPred_eq] using hout⟩
  have hcell (z : Z) : μ (S z ∩ ContinuousPath.shift a ⁻¹' B z) ≤ p * μ (S z) := by
    apply tight_restart_measure_le hM x a _ _ (hS z) (hB z)
    intro w hw
    have h := (tight_grid_center_mem m R hmR hw.1).2
    exact hp z z.2 (w a) (by rwa [hw.2] at h)
  rw [hpart]
  calc
    _ ≤ ∑' z : Z, μ (S z ∩ ContinuousPath.shift a ⁻¹' B z) := measure_iUnion_le _
    _ ≤ ∑' z : Z, p * μ (S z) := ENNReal.tsum_le_tsum hcell
    _ = p * μ (⋃ z : Z, S z) := by rw [measure_iUnion hdisj hSm, ENNReal.tsum_mul_left]
    _ ≤ p := by simpa only [mul_one] using mul_le_mul_right (prob_le_one : μ (⋃ z, S z) ≤ 1) p

/-- The probability of a large modulus is bounded by the containment error
and the number of grid times times a uniform local exit bound. -/
theorem tight_time_grid_bound {d : ℕ} {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    (x : Vec d) (m R : ℤ) (hmR : m ≤ R) {T δ : ℝ≥0} (hδ : 0 < δ)
    {eta : ℝ} (heta : Real.sqrt d * (3 : ℝ) ^ m < eta) {ε p : ℝ≥0∞}
    (hstay : (L x).toMeasure {w | ContinuousPath.exitTime (openCube 0 ((3 : ℝ) ^ R)) w ≤
      (T : ℝ≥0∞)} ≤ ε)
    (hp : ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) ∩ openCube 0 ((3 : ℝ) ^ (R + 1)),
      ∀ y ∈ openCube z ((3 : ℝ) ^ (m - 1)),
        (L y).toMeasure {w | ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ m)) w ≤
          ((2 * δ : ℝ≥0) : ℝ≥0∞)} ≤ p) :
    (L x).toMeasure {w | eta < SpontaneousStochasticity.Classical.pathModulus w T δ} ≤
      ε + ENNReal.ofReal ((T : ℝ) / (δ : ℝ) + 1) * p := by
  let μ := (L x).toMeasure
  let N := ⌊(T : ℝ) / (δ : ℝ)⌋₊ + 1
  let a (i : Fin N) : ℝ≥0 := (i.val : ℝ≥0) * δ
  let E (i : Fin N) := {w : ContinuousPath (Vec d) | w (a i) ∈ openCube 0 ((3 : ℝ) ^ R) ∧
    ContinuousPath.exitTime (openCube (tightGridCenter m (w (a i))) ((3 : ℝ) ^ m))
      (ContinuousPath.shift (a i) w) ≤ ((2 * δ : ℝ≥0) : ℝ≥0∞)}
  let F := {w : ContinuousPath (Vec d) |
    ContinuousPath.exitTime (openCube 0 ((3 : ℝ) ^ R)) w ≤ (T : ℝ≥0∞)}
  have hsub : {w | eta < SpontaneousStochasticity.Classical.pathModulus w T δ} ⊆
      F ∪ ⋃ i, E i := by
    intro w hw
    by_cases h : w ∈ F
    · exact Or.inl h
    · obtain ⟨i, hi, _, hout⟩ := tight_grid_exit_witness m R hmR hδ heta w hw (lt_of_not_ge h)
      exact Or.inr (mem_iUnion.mpr ⟨i, hi, hout⟩)
  have hN : (N : ℝ≥0∞) ≤ ENNReal.ofReal ((T : ℝ) / (δ : ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by
      push_cast [N]
      exact add_le_add_left (Nat.floor_le (by positivity)) 1)
  calc
    _ ≤ μ (F ∪ ⋃ i, E i) := measure_mono hsub
    _ ≤ μ F + μ (⋃ i, E i) := measure_union_le _ _
    _ ≤ ε + ∑ i : Fin N, μ (E i) := add_le_add hstay (measure_iUnion_fintype_le _ _)
    _ ≤ ε + ∑ _i : Fin N, p := by
      apply add_le_add_right
      exact Finset.sum_le_sum fun i _ => tight_selected_exit_measure hM x m R hmR (a i) _ hp
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact add_le_add_right (mul_le_mul_left hN p) ε

end SpontaneousStochasticity.Tight
