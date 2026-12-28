module

public import SpontaneousStochasticity.Blocks.FieldClass
public import SpontaneousStochasticity.Blocks.RetainedSums
public import SpontaneousStochasticity.Gauge.Cutoff
public import Algsuperdiff.Section3.Cutoff.Limit
import SpontaneousStochasticity.Blocks.FieldSymmetry
import SpontaneousStochasticity.Blocks.ValueMoments
import SpontaneousStochasticity.Blocks.MomentTools
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import SpontaneousStochasticity.CoarseObservables.Model
import SpontaneousStochasticity.Gridholder.ABK
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Algsuperdiff.Section3.Cutoff.Ellipticity
import Algsuperdiff.Section3.Provider.Orlicz.TsumTriangle
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # All local moments of finite cutoffs and increments -/

public section

namespace SpontaneousStochasticity.Blocks

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section5.Support
open Filter Homogenization Homogenization.Book.Ch02 Homogenization.IndependentSums MeasureTheory
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- With no omitted or flipped shells the stationary realization agrees with
the genuine cutoff on the common regularity event. -/
theorem retainedShellSum_eq_abk_cutoff (hg : 0 < gamma) (j : OmegaReg d gamma) (m : ℤ)
    (x : Vec d) :
    retainedShellSum m ∅ ∅ j.1 x = cutoff m (Gauge.cutoffSampleOfOmegaReg hg j) x := by
  let U : Set (Vec d) := {x}
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1 isCompact_closure_singleton
  let y : closure U := ⟨x, subset_closure (Set.mem_singleton x)⟩
  have hc := CoarseObservables.localCutoff_eq_abk_cutoff U m (Gauge.cutoffSampleOfOmegaReg hg j) y
  change CoarseObservables.localCutoff U m j.1 y = _ at hc
  rw [CoarseObservables.localCutoff_eq_tsum_of_omegaReg U hg] at hc
  rw [retainedShellSum_apply_of_omegaReg hg j]
  simpa [retainedShellWeight] using hc

private noncomputable def cutoffControlOnShellSpace (m : ℤ) (j : ShellSequence d) : ℝ :=
  ∑' r : ℕ, localCubeControl 0 (j (m - (r : ℤ)))

private theorem cutoffControlOnShellSpace_memLp (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (p : ℝ) (hp : 1 ≤ p) :
    MemLp (cutoffControlOnShellSpace m) (ENNReal.ofReal p) P.toMeasure := by
  let M := CoarseObservables.cutoffABKModel P hP ⟨1, zero_lt_one⟩
  let ν := (cutoffSampleLaw M).toMeasure
  let a := fun r : ℕ => cutoffGammaMajorant d gamma m 0 r
  let K := gammaTriangleConst 2 * ∑' r, a r
  have hK : 0 < K := mul_pos gammaTriangleConst_pos
    ((summable_cutoffGammaMajorant M.shellPrefix.gamma_pos m 0).tsum_pos
      (fun r => (cutoffGammaMajorant_pos d gamma m 0 r).le) 0 (cutoffGammaMajorant_pos d gamma m 0 0))
  have hC : IsBigOWith ν (gammaSigma 2) (cutoffLocalControl 0 m) K :=
    (Algsuperdiff.Section3.Provider.Orlicz.isBigOWith_iff_isBigO_of_nonneg
      (cutoffLocalControl_nonneg 0 m)).2 (isBigO_gammaSigma_cutoffLocalControl M 0 m)
  have he : eLpNorm (cutoffLocalControl 0 m) (ENNReal.ofReal p) ν < ⊤ :=
    (eLpNorm_le_of_gammaTwo (measurable_cutoffLocalControl 0 m)
      (cutoffLocalControl_nonneg 0 m) hK hp hC).trans_lt ENNReal.ofReal_lt_top
  have hmap : Measure.map (Subtype.val : CutoffSample d → ShellSequence d) ν = P.toMeasure :=
    map_cutoffSampleLaw_val M
  have hm : Measurable (cutoffControlOnShellSpace (d := d) m) := by
    exact Measurable.tsum fun r => (measurable_localCubeControl 0).comp (measurable_pi_apply _)
  have hnorm := eLpNorm_map_measure (μ := ν) (p := ENNReal.ofReal p)
    (g := cutoffControlOnShellSpace m) hm.aestronglyMeasurable measurable_subtype_coe.aemeasurable
  rw [hmap] at hnorm
  exact hnorm.trans_lt he

private theorem cutoff_operatorNorm_le_control (m : ℤ) (ω : CutoffSample d) {x : Vec d}
    (hx : x ∈ openCube (0 : Vec d) 1) :
    matrixOperatorNorm (cutoff m ω x) ≤ (d : ℝ) ^ 2 * cutoffLocalControl 0 m ω := by
  have hx' : x ∈ openCubeSet (originCube d 0) := by
    rw [← cubeSetAt_zero_eq_openCubeSet, Gridholder.gridholder_cubeSetAt_eq_openCube, zpow_zero]
    exact hx
  calc
    _ ≤ ∑ i : Fin d, ∑ k : Fin d, |cutoff m ω x i k| :=
      by
        rw [← Finset.sum_product']
        exact matrixOperatorNorm_le_sum_univ_abs_entry (cutoff m ω x)
    _ ≤ ∑ _i : Fin d, ∑ _k : Fin d, cutoffLocalControl 0 m ω :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
        abs_cutoff_entry_le_cutoffLocalControl 0 m ω hx' i k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The stationary cutoff has finite moments of all orders on the unit cube. -/
theorem retainedShellSum_unitCube_memLp (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (p : ℝ) (hp : 1 ≤ p) :
    MemLp (fun j => skewSupNorm (openCube (0 : Vec d) 1) (retainedShellSum m ∅ ∅ j))
      (ENNReal.ofReal p) P.toMeasure := by
  let Q := openCube (0 : Vec d) 1
  let Z (j : ShellSequence d) := skewSupNorm Q (retainedShellSum m ∅ ∅ j)
  let Y (j : ShellSequence d) := (d : ℝ) ^ 2 * cutoffControlOnShellSpace m j
  have hYm : MemLp Y (ENNReal.ofReal p) P.toMeasure :=
    (cutoffControlOnShellSpace_memLp hP m p hp).const_mul _
  have hZ : Measurable Z := by
    have hm := retainedShellSum_measurable_realization (d := d) m ∅ ∅
    have hm' (x : Vec d) : Measurable (fun j : ShellSequence d => retainedShellSum m ∅ ∅ j x) :=
      (@measurable_pi_apply (Vec d) (fun _ => Mat d) _ x).comp hm
    simpa only [Z, Q, zpow_zero] using
      skewSupNorm_measurable_of_continuous 0 (0 : Vec d)
        (fun j => (retainedShellSum m ∅ ∅ j).continuous) hm'
  have hg : 0 < gamma := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.gamma_pos
  have hreg : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d gamma :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).mpr
      (Model.omegaReg_measure_eq_one P hP)
  have hineq : ∀ᵐ j ∂P.toMeasure, ‖Z j‖ ≤ ‖Y j‖ := by
    filter_upwards [hreg] with j hj
    let ω := Gauge.cutoffSampleOfOmegaReg hg ⟨j, hj⟩
    let : Nonempty Q := ⟨⟨0, by
      intro i _
      change (0 : ℝ) - 1 / 2 < 0 ∧ (0 : ℝ) < 0 + 1 / 2
      norm_num⟩⟩
    have hz0 : 0 ≤ Z j := Real.iSup_nonneg fun _ => matrixOperatorNorm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hz0]
    refine le_trans ?_ (Real.le_norm_self _)
    apply ciSup_le
    intro x
    rw [retainedShellSum_eq_abk_cutoff hg (j := ⟨j, hj⟩)]
    exact cutoff_operatorNorm_le_control m ω x.2
  exact hYm.mono hZ.aestronglyMeasurable hineq

private theorem finite_increment_operatorNorm_le (m n : ℤ) (hmn : m ≤ n)
    (ω : CutoffSample d) {x : Vec d} (hx : x ∈ openCube (0 : Vec d) 1) :
    matrixOperatorNorm (finiteShellIncrement ω.1 m n x) ≤
      (d : ℝ) ^ 2 * (cutoffLocalControl 0 n ω + cutoffLocalControl 0 m ω) := by
  have hx' : x ∈ openCubeSet (originCube d 0) := by
    rw [← cubeSetAt_zero_eq_openCubeSet, Gridholder.gridholder_cubeSetAt_eq_openCube, zpow_zero]
    exact hx
  calc
    _ ≤ ∑ i : Fin d, ∑ k : Fin d, |finiteShellIncrement ω.1 m n x i k| :=
      by
        rw [← Finset.sum_product']
        exact matrixOperatorNorm_le_sum_univ_abs_entry (finiteShellIncrement ω.1 m n x)
    _ ≤ ∑ _i : Fin d, ∑ _k : Fin d, (cutoffLocalControl 0 n ω + cutoffLocalControl 0 m ω) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
      rw [← cutoff_sub_cutoff_eq_finiteShellIncrement ω hmn x, Matrix.sub_apply]
      exact (abs_sub _ _).trans (add_le_add (abs_cutoff_entry_le_cutoffLocalControl 0 n ω hx' i k)
        (abs_cutoff_entry_le_cutoffLocalControl 0 m ω hx' i k))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Finite increments have finite moments of all orders on the unit cube. -/
theorem finiteShellIncrement_unitCube_memLp (hP : ShellLaw d gamma cstar P)
    (a b : ℤ) (hab : a ≤ b) (p : ℝ) (hp : 1 ≤ p) :
    MemLp (fun j => skewSupNorm (openCube (0 : Vec d) 1) (finiteShellIncrement j a b))
      (ENNReal.ofReal p) P.toMeasure := by
  let Q := openCube (0 : Vec d) 1
  let Z (j : ShellSequence d) := skewSupNorm Q (finiteShellIncrement j a b)
  let Y (j : ShellSequence d) :=
    (d : ℝ) ^ 2 * (cutoffControlOnShellSpace b j + cutoffControlOnShellSpace a j)
  have hYm : MemLp Y (ENNReal.ofReal p) P.toMeasure :=
    ((cutoffControlOnShellSpace_memLp hP b p hp).add
      (cutoffControlOnShellSpace_memLp hP a p hp)).const_mul _
  have hZ : Measurable Z := by
    simpa only [Z, Q, zpow_zero] using
      skewSupNorm_measurable_of_continuous 0 (0 : Vec d)
        (fun j => continuous_finite_increment j a b) (measurable_finite_increment_eval a b)
  have hg : 0 < gamma := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.gamma_pos
  have hreg : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d gamma :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).mpr
      (Model.omegaReg_measure_eq_one P hP)
  have hineq : ∀ᵐ j ∂P.toMeasure, ‖Z j‖ ≤ ‖Y j‖ := by
    filter_upwards [hreg] with j hj
    let ω := Gauge.cutoffSampleOfOmegaReg hg ⟨j, hj⟩
    let : Nonempty Q := ⟨⟨0, by
      intro i _
      change (0 : ℝ) - 1 / 2 < 0 ∧ (0 : ℝ) < 0 + 1 / 2
      norm_num⟩⟩
    have hz0 : 0 ≤ Z j := Real.iSup_nonneg fun _ => matrixOperatorNorm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hz0]
    refine le_trans ?_ (Real.le_norm_self _)
    apply ciSup_le
    intro x
    exact finite_increment_operatorNorm_le a b hab ω x.2
  exact hYm.mono hZ.aestronglyMeasurable hineq

end SpontaneousStochasticity.Blocks
