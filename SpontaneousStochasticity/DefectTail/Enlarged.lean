module

public import SpontaneousStochasticity.CoarseObservables.Model
public import SpontaneousStochasticity.Statements.Defs.OmegaReg
public import Algsuperdiff.Section3.Cutoff.CoefficientFamily
public import Algsuperdiff.Section3.Cutoff.Symmetry
public import Algsuperdiff.Section3.Observable.Comparator
import SpontaneousStochasticity.DefectTail.OwnScale
import SpontaneousStochasticity.DefectTail.Tiling
import Algsuperdiff.Section3.Provider.BadEvents.TranslationCovariance
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper

/-! # The translated, signed defect tail on the enlarged cutoff cube -/

public section

namespace SpontaneousStochasticity.DefectTail

open MeasureTheory Homogenization.Book.Ch02
open Homogenization (Mat Vec TriadicCube originCube triadicCubeShift
  descendantsAtDepth descendantsAtDepth_card scale_eq_sub_of_mem_descendantsAtDepth)
open Algsuperdiff.Section3 Cutoff
open SpontaneousStochasticity.CoarseObservables

private theorem measureReal_preimage_of_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → Ω} (hf : Measurable f) (hmap : Measure.map f μ = μ)
    {A : Set Ω} (hA : NullMeasurableSet A μ) :
    μ.real (f ⁻¹' A) = μ.real A := by
  rw [measureReal_def, measureReal_def]
  congr 1
  rw [← hmap] at hA
  exact (Measure.map_apply₀ hf.aemeasurable hA).symm.trans (congrArg (fun m => m A) hmap)

private theorem literal_tile_tail_eq {d : ℕ} [NeZero d] (M : ABKModel d)
    (Q : TriadicCube d) (r : ℝ) :
    let μ := (cutoffSampleLaw M).toMeasure
    μ.real {ω | 2 * r < HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (coefficientCutoffTriadicCoeffFamily M Q.scale ω)
      (Observable.isotropicComparatorMatrix (Annealed.sigmaBar M Q.scale))} =
    μ.real {ω | 2 * r < Observable.cutoffHomogenizationError M Q.scale
      ⟨1 / 32, by norm_num⟩ ω} ∧
    NullMeasurableSet
      {ω | 2 * r < HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
        (coefficientCutoffTriadicCoeffFamily M Q.scale ω)
        (Observable.isotropicComparatorMatrix (Annealed.sigmaBar M Q.scale))} μ := by
  let μ := (cutoffSampleLaw M).toMeasure
  let s : {s : ℝ // 0 < s} := ⟨1 / 32, by norm_num⟩
  let f := translateCutoffSample (triadicCubeShift Q)
  let A : Set (CutoffSample d) :=
    {ω | 2 * r < Observable.cutoffHomogenizationError M Q.scale s ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (Observable.measurable_cutoffHomogenizationError M Q.scale s)
  have he := Observable.cutoffHomogenizationError_ae_eq_homogenizationErrorOnCube M Q.scale s
  have he' : ∀ᵐ ω ∂μ, Observable.cutoffHomogenizationError M Q.scale s (f ω) =
      HomogenizationErrorOnCube (originCube d Q.scale) (1 / 32) .infinity (.finite 2)
        (coefficientCutoffTriadicCoeffFamily M Q.scale (f ω))
        (Observable.isotropicComparatorMatrix (Annealed.sigmaBar M Q.scale)) := by
    refine ae_of_ae_map (μ := μ) (f := f)
      (p := fun ω => Observable.cutoffHomogenizationError M Q.scale s ω =
        HomogenizationErrorOnCube (originCube d Q.scale) (1 / 32) .infinity (.finite 2)
          (coefficientCutoffTriadicCoeffFamily M Q.scale ω)
          (Observable.isotropicComparatorMatrix (Annealed.sigmaBar M Q.scale)))
      (measurable_translateCutoffSample (triadicCubeShift Q)).aemeasurable ?_
    change ∀ᵐ ω ∂Measure.map (translateCutoffSample (triadicCubeShift Q))
      (cutoffSampleLaw M).toMeasure, _
    rw [map_translateCutoffSample_cutoffSampleLaw]
    exact he
  have hcongr :
      {ω | 2 * r < HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
        (coefficientCutoffTriadicCoeffFamily M Q.scale ω)
        (Observable.isotropicComparatorMatrix (Annealed.sigmaBar M Q.scale))} =ᵐ[μ]
        f ⁻¹' A := by
    filter_upwards [he'] with ω hω
    change (2 * r < HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) _ _) =
      (2 * r < Observable.cutoffHomogenizationError M Q.scale s (f ω))
    rw [hω, Provider.BadEvents.homogenizationErrorOnCube_translateCutoffSample]
  have hf := measurable_translateCutoffSample (triadicCubeShift Q)
  exact ⟨(measureReal_congr hcongr).trans
    (measureReal_preimage_of_map_eq hf (map_translateCutoffSample_cutoffSampleLaw M _)
      hA.nullMeasurableSet), (hf hA).nullMeasurableSet.congr hcongr.symm⟩

private theorem map_negate_translate_cutoff {d : ℕ} (M : ABKModel d) (z : Vec d) :
    Measure.map (negateCutoffSample ∘ translateCutoffSample z) (cutoffSampleLaw M).toMeasure =
      (cutoffSampleLaw M).toMeasure := by
  rw [← Measure.map_map measurable_negateCutoffSample (measurable_translateCutoffSample z),
    map_translateCutoffSample_cutoffSampleLaw, map_negateCutoffSample_cutoffSampleLaw]

/-- At the cutoff scale each sign obeys the same tail bound, uniformly in
the cube and its translation. The per-witness threshold is `r`. -/
theorem signed_cutoff_own_scale_defect_tail {d : ℕ} [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ κ : ℝ, 0 < γ₀ ∧ 0 < κ ∧ ∀ r : ℝ, 0 < r →
      ∃ a : ℝ, 0 < a ∧ (r ≤ 1 → κ * r ^ 2 ≤ a) ∧
      ∀ {γ : ℝ}, γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (Q : TriadicCube d) (z : Vec d) (negative : Bool),
        let M := cutoffABKModel P hP ν
        let a₀ := Observable.isotropicComparatorMatrix (effectiveDiffusivity P hP Q.scale ν)
        let f := if negative then negateCutoffSample ∘ translateCutoffSample z
          else translateCutoffSample z
        (cutoffSampleLaw M).toMeasure.real
          {ω | 2 * r < HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
            (coefficientCutoffTriadicCoeffFamily M Q.scale (f ω)) a₀} ≤
          2 * Real.exp 1 * Real.exp (-(a / γ)) := by
  obtain ⟨γ₀, κ, hγ₀, hκ, hown⟩ := cutoff_own_scale_defect_tail d hcstar
  refine ⟨γ₀, κ, hγ₀, hκ, ?_⟩
  intro r hr
  obtain ⟨b, hb, hrate, hown⟩ := hown r hr
  refine ⟨b, hb, hrate, ?_⟩
  intro γ hγ P hP ν Q z negative
  let M := cutoffABKModel P hP ν
  let μ := (cutoffSampleLaw M).toMeasure
  let a₀ : Mat d := Observable.isotropicComparatorMatrix (Annealed.sigmaBar M Q.scale)
  let A : Set (CutoffSample d) :=
    {ω | 2 * r < HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (coefficientCutoffTriadicCoeffFamily M Q.scale ω) a₀}
  let f : CutoffSample d → CutoffSample d :=
    if negative then negateCutoffSample ∘ translateCutoffSample z else translateCutoffSample z
  have hf : Measurable f := by
    cases negative
    · exact measurable_translateCutoffSample z
    · exact measurable_negateCutoffSample.comp (measurable_translateCutoffSample z)
  have hmap : Measure.map f μ = μ := by
    cases negative
    · exact map_translateCutoffSample_cutoffSampleLaw M z
    · exact map_negate_translate_cutoff M z
  have hmeas : NullMeasurableSet A μ := (literal_tile_tail_eq M Q r).2
  dsimp only
  rw [effectiveDiffusivity_eq_sigmaBar]
  change μ.real (f ⁻¹' A) ≤ _
  rw [measureReal_preimage_of_map_eq hf hmap hmeas, (literal_tile_tail_eq M Q r).1]
  exact hown hγ P hP ν Q.scale

/-- The enlarged cube's squared defect is at most `3^(3d)+3` times the
largest squared defect among its depth-three tiles. -/
theorem cutoff_defect_sq_le_depth_three_tile_max {d : ℕ} [NeZero d]
    (Q : TriadicCube d) (a : TriadicCoeffFamily d) (a₀ : Mat d) {s : ℝ} (hs : 0 < s) :
    (HomogenizationErrorOnCube Q s .infinity (.finite 2) a a₀) ^ 2 ≤
      ((3 : ℝ) ^ (3 * d) + 3) * finsetSupReal (descendantsAtDepth Q 3) (fun R =>
        (HomogenizationErrorOnCube R s .infinity (.finite 2) a a₀) ^ 2) := by
  apply cutoff_defect_sq_le_of_depth_three_tiles Q a a₀ hs
  intro R hR
  unfold finsetSupReal
  exact le_csSup ((Set.toFinite _).image _).bddAbove ⟨R, hR, rfl⟩

private theorem enlarged_one_sign {d : ℕ} [NeZero d] (M : ABKModel d)
    (m : ℤ) (Q : TriadicCube d) (hQ : Q.scale = m + 3) {η δ : ℝ} (hη : 0 < η)
    (hδ : ∀ R : TriadicCube d, R.scale = m →
      (cutoffSampleLaw M).toMeasure.real
        {ω | 2 * (η / (2 * Real.sqrt ((3 : ℝ) ^ (3 * d) + 3))) <
          HomogenizationErrorOnCube R (1 / 32) .infinity (.finite 2)
            (coefficientCutoffTriadicCoeffFamily M m ω)
            (Observable.isotropicComparatorMatrix (Annealed.sigmaBar M m))} ≤ δ)
    (f : CutoffSample d → CutoffSample d) (hf : Measurable f)
    (hmap : Measure.map f (cutoffSampleLaw M).toMeasure = (cutoffSampleLaw M).toMeasure) :
    (cutoffSampleLaw M).toMeasure.real
      {ω | η < HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
        (coefficientCutoffTriadicCoeffFamily M m (f ω))
        (Observable.isotropicComparatorMatrix (Annealed.sigmaBar M m))} ≤ 3 ^ (3 * d) * δ := by
  let μ := (cutoffSampleLaw M).toMeasure
  let D := descendantsAtDepth Q 3
  let K : ℝ := (3 : ℝ) ^ (3 * d) + 3
  let r := η / (2 * Real.sqrt K)
  let a₀ : Mat d := Observable.isotropicComparatorMatrix (Annealed.sigmaBar M m)
  let a := coefficientCutoffTriadicCoeffFamily M m
  let A : TriadicCube d → Set (CutoffSample d) := fun R =>
    {ω | 2 * r < HomogenizationErrorOnCube R (1 / 32) .infinity (.finite 2) (a ω) a₀}
  have hK : 0 < K := by dsimp [K]; positivity
  have hr : 0 < r := div_pos hη (mul_pos (by norm_num) (Real.sqrt_pos.2 hK))
  have hmul : K * (2 * r) ^ 2 = η ^ 2 := by
    have hfactor : 2 * r * Real.sqrt K = η := by
      dsimp only [r]
      field_simp [(Real.sqrt_pos.2 hK).ne']
    calc
      _ = (2 * r * Real.sqrt K) ^ 2 := by
        rw [mul_pow (2 * r) (Real.sqrt K) 2, Real.sq_sqrt hK.le, mul_comm]
      _ = _ := by rw [hfactor]
  have hsub :
      {ω | η < HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) (a (f ω)) a₀} ⊆
        ⋃ R ∈ D, f ⁻¹' A R := by
    intro ω hω
    by_contra hn
    have htile (R : TriadicCube d) (hR : R ∈ D) :
        (HomogenizationErrorOnCube R (1 / 32) .infinity (.finite 2) (a (f ω)) a₀) ^ 2 ≤
          (2 * r) ^ 2 := by
      have hRle : HomogenizationErrorOnCube R (1 / 32) .infinity (.finite 2) (a (f ω)) a₀ ≤
          2 * r := by
        apply le_of_not_gt
        intro hgt
        exact hn (Set.mem_iUnion.2 ⟨R, Set.mem_iUnion.2 ⟨hR, hgt⟩⟩)
      have hnn := Provider.ErrorComparison.homogenizationErrorOnCube_infinity_two_nonneg
        R (a (f ω)) a₀ (by norm_num : (0 : ℝ) < 1 / 32)
      exact pow_le_pow_left₀ hnn hRle 2
    have hB := cutoff_defect_sq_le_of_depth_three_tiles Q (a (f ω)) a₀
      (by norm_num : (0 : ℝ) < 1 / 32) htile
    change _ ≤ K * (2 * r) ^ 2 at hB
    rw [hmul] at hB
    exact (not_lt_of_ge hB) (pow_lt_pow_left₀ hω hη.le (by decide : (2 : ℕ) ≠ 0))
  have hcount : D.card = 3 ^ (3 * d) := by
    rw [descendantsAtDepth_card, ← pow_mul, Nat.mul_comm]
  calc
    _ ≤ μ.real (⋃ R ∈ D, f ⁻¹' A R) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ R ∈ D, μ.real (f ⁻¹' A R) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _R ∈ D, δ := by
      apply Finset.sum_le_sum
      intro R hR
      have hRs := scale_eq_sub_of_mem_descendantsAtDepth hR
      have hRm : R.scale = m := by omega
      have hmeas : NullMeasurableSet (A R) μ := by
        dsimp only [A, a, a₀]
        rw [← hRm]
        exact (literal_tile_tail_eq M R r).2
      rw [measureReal_preimage_of_map_eq hf hmap hmeas]
      exact hδ R hRm
    _ = _ := by simp [hcount]

/-- Lemma 3.9: the tail of the larger of the defects of the two signs, on every translate of the
cube. -/
theorem signed_cutoff_defect_tail {d : ℕ} [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ c : ℝ, 0 < γ₀ ∧ 0 < c ∧ ∀ η : ℝ, 0 < η →
      ∃ a : ℝ, 0 < a ∧ (η ≤ 1 → c * η ^ 2 ≤ a) ∧
      ∀ {γ : ℝ}, γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d),
        let M := cutoffABKModel P hP ν
        let Q := originCube d (m + 3)
        let a₀ := Observable.isotropicComparatorMatrix (effectiveDiffusivity P hP m ν)
        P.toMeasure.real ((Subtype.val : CutoffSample d → ShellSequence d) ''
          {ω | ω.1 ∈ OmegaReg d γ ∧ η <
            max (HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
              (coefficientCutoffTriadicCoeffFamily M m (translateCutoffSample z ω)) a₀)
              (HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
                (coefficientCutoffTriadicCoeffFamily M m
                  (negateCutoffSample (translateCutoffSample z ω))) a₀)}) ≤
          4 * Real.exp 1 * 3 ^ (3 * d) * Real.exp (-(a / γ)) := by
  obtain ⟨γ₀, κ, hγ₀, hκ, hown⟩ := cutoff_own_scale_defect_tail d hcstar
  let L : ℝ := 2 * Real.sqrt ((3 : ℝ) ^ (3 * d) + 3)
  have hL : 1 ≤ L := by
    have hK : 1 ≤ (3 : ℝ) ^ (3 * d) + 3 := by
      linarith only [show 0 ≤ (3 : ℝ) ^ (3 * d) by positivity]
    have hsqrt := Real.sqrt_le_sqrt hK
    rw [Real.sqrt_one] at hsqrt
    dsimp only [L]
    linarith only [hsqrt]
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  refine ⟨γ₀, κ / L ^ 2, hγ₀, by positivity, ?_⟩
  intro η hη
  let r := η / L
  have hr : 0 < r := div_pos hη hLpos
  obtain ⟨b, hb, hrate, hown⟩ := hown r hr
  refine ⟨b, hb, ?_, ?_⟩
  · intro hη₁
    have hr₁ : r ≤ 1 := (div_le_one hLpos).2 (hη₁.trans hL)
    calc
      κ / L ^ 2 * η ^ 2 = κ * r ^ 2 := by dsimp only [r]; rw [div_pow]; ring
      _ ≤ b := hrate hr₁
  intro γ hγ P hP ν m z
  let M := cutoffABKModel P hP ν
  let μ := (cutoffSampleLaw M).toMeasure
  let Q := originCube d (m + 3)
  let a₀ : Mat d := Observable.isotropicComparatorMatrix (Annealed.sigmaBar M m)
  let δ := 2 * Real.exp 1 * Real.exp (-(b / γ))
  let f := translateCutoffSample (d := d) z
  let g : CutoffSample d → CutoffSample d := negateCutoffSample ∘ f
  have hf := measurable_translateCutoffSample (d := d) z
  have hfmap := map_translateCutoffSample_cutoffSampleLaw M z
  have hg := (measurable_negateCutoffSample (d := d)).comp hf
  have hgmap : Measure.map g μ = μ := map_negate_translate_cutoff M z
  have hδ (R : TriadicCube d) (hR : R.scale = m) :
      μ.real {ω | 2 * r < HomogenizationErrorOnCube R (1 / 32) .infinity (.finite 2)
        (coefficientCutoffTriadicCoeffFamily M m ω) a₀} ≤ δ := by
    dsimp only [a₀]
    rw [← hR, (literal_tile_tail_eq M R r).1, hR]
    exact hown hγ P hP ν m
  have hplus := enlarged_one_sign M m Q rfl hη hδ f hf hfmap
  have hminus := enlarged_one_sign M m Q rfl hη hδ g hg hgmap
  let E := fun ω => HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
    (coefficientCutoffTriadicCoeffFamily M m ω) a₀
  let A : Set (CutoffSample d) :=
    {ω | ω.1 ∈ OmegaReg d γ ∧ η < max (E (f ω)) (E (g ω))}
  change P.toMeasure.real (Subtype.val '' _) ≤ _
  rw [effectiveDiffusivity_eq_sigmaBar]
  change P.toMeasure.real (Subtype.val '' A) ≤ _
  have hcoe : MeasurableEmbedding (Subtype.val : CutoffSample d → ShellSequence d) :=
    MeasurableEmbedding.subtype_coe (measurableSet_lowerTailGoodSet d)
  have hPmap : Measure.map (Subtype.val : CutoffSample d → ShellSequence d) μ = P.toMeasure :=
    map_cutoffSampleLaw_val M
  have hAmap : P.toMeasure.real (Subtype.val '' A) = μ.real A := by
    simp only [measureReal_def]
    rw [← hPmap, hcoe.map_apply, Set.preimage_image_eq _ hcoe.injective]
  have hsubset : A ⊆ {ω | η < E (f ω)} ∪ {ω | η < E (g ω)} := by
    intro ω hω
    exact lt_max_iff.mp hω.2
  rw [hAmap]
  calc
    _ ≤ μ.real ({ω | η < E (f ω)} ∪ {ω | η < E (g ω)}) :=
      measureReal_mono hsubset (measure_ne_top μ _)
    _ ≤ μ.real {ω | η < E (f ω)} + μ.real {ω | η < E (g ω)} :=
      measureReal_union_le _ _
    _ ≤ (3 : ℝ) ^ (3 * d) * δ + (3 : ℝ) ^ (3 * d) * δ :=
      add_le_add hplus hminus
    _ = _ := by dsimp [δ]; ring

end SpontaneousStochasticity.DefectTail
