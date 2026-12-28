module

public import SpontaneousStochasticity.Defect.Class
public import Homogenization.Book.Ch02.HomogenizationError
public import SpontaneousStochasticity.Ergodic.ShellStationarity
import SpontaneousStochasticity.Deductions.Defect.MeanDecay
import SpontaneousStochasticity.Deductions.Defect.Ellipticity
import SpontaneousStochasticity.Defect.MomentDecay
import SpontaneousStochasticity.Defect.DefectMeasurable
import SpontaneousStochasticity.Defect.ExceptionalMoment
import SpontaneousStochasticity.Defect.Transpose

/-! # Fixed-cutoff decay and the exceptional-event tail -/

public section

namespace SpontaneousStochasticity.Deductions.Defect

open Homogenization (Mat Vec scalarMatrix originCube)
open Homogenization.Book.Ch02 MeasureTheory Grad
open SpontaneousStochasticity.Defect
open Algsuperdiff.Frozen.Assumptions (ShellField)
open CoarseObservables (relativeCoarseEllipticity)
open scoped ENNReal

/-- The two moment estimates and the exceptional-event bound with the decay
exponent of Proposition 4.8, for a general finite-range cutoff field. -/
theorem fixedCutoff_decay_with_rate {d : ℕ} [NeZero d] {A₀ ι : ℝ} (hA : 1 ≤ A₀) (hι : 1 ≤ ι) :
    ∃ cFC αFC CFC : ℝ, 0 < cFC ∧ cFC ≤ 1 / 4 ∧ 0 < αFC ∧ αFC ≤ 1 / 384 ∧ 0 < CFC ∧
      ∃ Cₚ : ℝ → ℝ, (∀ p, 1 ≤ p → 0 < Cₚ p) ∧
      ∃ nδ : ℝ → ℕ,
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
      (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
      (ν : {v : ℝ // 0 < v}), IsFixedCutoffClass P κ ν r A₀ ι cFC →
      ∀ (m : ℤ), r ≤ m → ∀ (z : Vec d),
        let μ := shellSkewCoeffLaw P ν hκ
        let s₀ : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity μ,
          (shell_effectiveConductivity_limit hP hκ ν.1 ν.2).1⟩
        let Q := originCube d m
        let F := fun ω => finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω)
        let Ft := fun ω => finiteRangeCoeffFamily (stationarySkewField_neg hκ) ν
          (ShellField.translateSequence z ω)
        let Z := fun ω => relativeCoarseEllipticity Q (F ω) (1 / 32) s₀
        let η := fun ω => HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) (F ω) (scalarMatrix s₀)
        let g := ((m - r : ℤ) : ℝ)
        shellMeanDefect μ m ≤ CFC * (3 : ℝ) ^ (-αFC * g) ∧
        (∀ p : ℝ, 1 ≤ p →
          eLpNorm Z (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (Cₚ p) ∧
          eLpNorm η (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (Cₚ p * (3 : ℝ) ^ (-αFC * g))) ∧
        (∀ δ : ℝ, 0 < δ → r + (nδ δ : ℤ) ≤ m →
          P.toMeasure.real {ω | δ * (3 : ℝ) ^ (-αFC * g) < η ω} ≤
            CFC * Real.exp (-cFC * (3 : ℝ) ^ (cFC * g))) ∧
        (∀ ω, relativeCoarseEllipticity Q (Ft ω) (1 / 32) s₀ = Z ω ∧
          HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) (Ft ω) (scalarMatrix s₀) = η ω) ∧
        shellMeanDefect (shellSkewCoeffLaw P ν (stationarySkewField_neg hκ)) m = shellMeanDefect μ m := by
  obtain ⟨c₀, α, Bmean, hc₀, hc₀', hα, hα', hBmean, hMean⟩ :=
    Deductions.Defect.finiteCutoff_mean_response_decay (d := d) hA hι
  obtain ⟨C, D, c, hC, hD, hc, hTail⟩ := finiteCutoff_defect_tail_of_mean_decay (d := d)
    hA hι hBmean.le hα hα'
  obtain ⟨M, C₁, c₁, hM, hC₁, hc₁, B, hB, hControl⟩ :=
    Deductions.Defect.finiteCutoff_ellipticity_control (d := d) hA hι
  let cFC := min c₀ c
  let β := min (1 / 192 : ℝ) (α / 8)
  let αFC := β / 2
  let CFC := max Bmean C
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  have hαFC : 0 < αFC := by dsimp only [αFC]; positivity
  have hαFC' : αFC ≤ 1 / 384 := by
    dsimp only [αFC]
    linarith only [min_le_left (1 / 192 : ℝ) (α / 8)]
  have hαFCα : αFC ≤ α := by
    dsimp only [αFC]
    linarith only [min_le_right (1 / 192 : ℝ) (α / 8), hα]
  have hMom (p : ℝ) (hp : 1 ≤ p) :=
    finiteCutoff_moment_decay_of_tail hD hC hc hαFC hp
      (Real.sqrt_nonneg (2 * B p))
  choose B' hB' hMom' using hMom
  have hδ (δ : ℝ) (hδ : 0 < δ) := finiteCutoff_threshold_of_decay hD hβ hδ
  choose nδ hnδ hthreshold using hδ
  classical
  let Cₚ (p : ℝ) := if hp : 1 ≤ p then max (B p) (B' p hp) else 1
  let N (δ : ℝ) := if hδ : 0 < δ then nδ δ hδ else 4
  refine ⟨cFC, αFC, CFC, lt_min hc₀ hc, (min_le_left _ _).trans hc₀', hαFC, hαFC',
    hBmean.trans_le (le_max_left _ _), Cₚ, ?_, N, ?_⟩
  · intro p hp
    rw [show Cₚ p = max (B p) (B' p hp) by simp only [Cₚ, dite_eq_left hp]]
    exact (hB p hp).trans_le (le_max_left _ _)
  intro γ cstar P hP κ r hκ ν hclass m hrm z μ s₀ Q F Ft Z η g
  obtain ⟨hκ', ⟨hpos, _, hm⟩, hJr⟩ := hclass
  have hJr' : shellMeanDefect μ r ≤ c₀ := hJr.trans (min_le_left _ _)
  have hm' : ∀ p : ℝ, 1 ≤ p →
      eLpNorm (fun ω => relativeCoarseEllipticity (originCube d r)
        (finiteRangeCoeffFamily hκ ν ω) (1 / 64) s₀) (ENNReal.ofReal p) P.toMeasure ≤
          ENNReal.ofReal (A₀ * p ^ ι) := hm
  have hJ := hMean hP hκ ν hm' hJr'
  let n := (m - r).toNat
  have hn : m - (n : ℤ) = r := by dsimp only [n]; omega
  have hng : (n : ℝ) = g := by
    dsimp only [n, g]
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hrm)
  have hg : 0 ≤ g := hng ▸ Nat.cast_nonneg (α := ℝ) n
  let f := ShellField.translateSequence z
  have hf := Ergodic.shellLaw_measurePreserving_translate hP z
  let F₀ := finiteRangeCoeffFamily hκ ν
  let Z₀ := fun ω => relativeCoarseEllipticity Q (F₀ ω) (1 / 32) s₀
  let η₀ := fun ω => HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) (F₀ ω) (scalarMatrix s₀)
  have hηa := finiteCutoff_defect_aestronglyMeasurable hκ ν Q (s := 1 / 32) (by norm_num) s₀
  have hη₀ (ω : ShellSequence d) : 0 ≤ η₀ ω :=
    finiteCutoff_defect_nonneg Q (F₀ ω) (by norm_num) s₀
  have hZa := finiteCutoff_ellipticity_aestronglyMeasurable hκ ν Q (s := 1 / 32) (by norm_num) s₀
  have hZ (ω : ShellSequence d) : 0 ≤ Z₀ ω := by
    obtain ⟨h, hle, _, _⟩ :=
      finiteCutoff_scaled_blocks_le_ellipticity Q (F₀ ω) s₀ (s := 1 / 32) (by norm_num)
    exact h.trans hle
  have hZmom := (hControl hP hκ ν s₀ hm' Q n hn).2
  have ht (hn₄ : 4 ≤ n) : P.toMeasure.real {ω | D * (3 : ℝ) ^ (-β * (n : ℝ)) < η₀ ω} ≤
      C * Real.exp (-c * (3 : ℝ) ^ (c * (n : ℝ))) := hTail hP hκ ν hm' hJ Q n hn hn₄
  have hmoment (p : ℝ) (hp : 1 ≤ p) :
      eLpNorm η₀ (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (B' p hp * (3 : ℝ) ^ (-αFC * g)) := by
    have h₂ := finiteCutoff_defect_eLpNorm_twice_le hκ ν s₀ Q (zero_lt_one.trans_le hp) (hB p hp).le (hZmom p hp)
    rw [← hng]
    apply hMom' p hp hηa n h₂
    intro hn₄
    change P.toMeasure.real {ω | D * (3 : ℝ) ^ (-2 * αFC * (n : ℝ)) < ‖η₀ ω‖} ≤ _
    have hnorm (ω : ShellSequence d) : ‖η₀ ω‖ = η₀ ω := Real.norm_of_nonneg (hη₀ ω)
    simp only [hnorm, show -2 * αFC = -β by dsimp only [αFC]; ring]
    exact ht hn₄
  refine ⟨(hJ m hrm).trans ?_, ?_, ?_, ?_, (shell_meanDefect_adjoint ν hκ m).2⟩
  · exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hαFCα) hg])) (by positivity)
      (hBmean.le.trans (le_max_left _ _))
  · intro p hp
    have hZ₀ : eLpNorm Z₀ (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (B p) := by
      refine (eLpNorm_mono_real hZa (fun ω => ?_)).trans (hZmom p hp)
      rw [Real.norm_of_nonneg (hZ ω)]
      exact finiteCutoff_ellipticity_antitone Q (F₀ ω) s₀ (by norm_num) (by norm_num)
    change eLpNorm (Z₀ ∘ f) _ _ ≤ _ ∧ eLpNorm (η₀ ∘ f) _ _ ≤ _
    rw [eLpNorm_comp_measurePreserving hZa hf, eLpNorm_comp_measurePreserving hηa hf]
    rw [show Cₚ p = max (B p) (B' p hp) by simp only [Cₚ, dite_eq_left hp]]
    exact ⟨hZ₀.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
      (hmoment p hp).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))⟩
  · intro δ hδ hNm
    have hNn : nδ δ hδ ≤ n := by
      rw [show N δ = nδ δ hδ by simp only [N, dite_eq_left hδ]] at hNm
      dsimp only [n]
      omega
    let E := {ω | δ * (3 : ℝ) ^ (-αFC * g) < η₀ ω}
    have hE : NullMeasurableSet E P.toMeasure :=
      nullMeasurableSet_lt aemeasurable_const hηa.aemeasurable
    change P.toMeasure.real (f ⁻¹' E) ≤ _
    rw [Measure.real, Measure.measure_preimage_of_map_eq_self hf.map_eq hf.measurable.aemeasurable hE, ← Measure.real]
    have hsmall := hthreshold δ hδ n hNn
    rw [hng] at hsmall
    have hsub : E ⊆ {ω | D * (3 : ℝ) ^ (-β * (n : ℝ)) < η₀ ω} := by
      intro ω hw
      rw [hng]
      exact hsmall.trans_lt hw
    refine (measureReal_mono hsub).trans ((ht ((hnδ δ hδ).trans hNn)).trans ?_)
    rw [hng]
    apply mul_le_mul (le_max_right _ _) _ (Real.exp_pos _).le
      (hBmean.le.trans (le_max_left _ _))
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hg)) (by positivity)
      hc.le
  · intro ω
    exact finiteCutoff_sample_gauges_neg hκ ν Q (1 / 32) s₀ (ShellField.translateSequence z ω)

/-- For a general finite-range cutoff field, the mean defect and its moments
decay with uniform constants, and the same bounds apply to its transpose. -/
theorem fixedCutoff_defect_decay_and_tail {d : ℕ} [NeZero d] {A₀ ι : ℝ} (hA : 1 ≤ A₀) (hι : 1 ≤ ι) :
    ∃ cFC αFC CFC : ℝ, 0 < cFC ∧ cFC ≤ 1 / 4 ∧ 0 < αFC ∧ αFC ≤ 1 / 4 ∧ 0 < CFC ∧
      ∃ Cₚ : ℝ → ℝ, (∀ p, 1 ≤ p → 0 < Cₚ p) ∧
      ∃ nδ : ℝ → ℕ,
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
      (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
      (ν : {v : ℝ // 0 < v}), IsFixedCutoffClass P κ ν r A₀ ι cFC →
      ∀ (m : ℤ), r ≤ m → ∀ (z : Vec d),
        let μ := shellSkewCoeffLaw P ν hκ
        let s₀ : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity μ,
          (shell_effectiveConductivity_limit hP hκ ν.1 ν.2).1⟩
        let Q := originCube d m
        let F := fun ω => finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω)
        let Ft := fun ω => finiteRangeCoeffFamily (stationarySkewField_neg hκ) ν
          (ShellField.translateSequence z ω)
        let Z := fun ω => relativeCoarseEllipticity Q (F ω) (1 / 32) s₀
        let η := fun ω => HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) (F ω) (scalarMatrix s₀)
        let g := ((m - r : ℤ) : ℝ)
        shellMeanDefect μ m ≤ CFC * (3 : ℝ) ^ (-αFC * g) ∧
        (∀ p : ℝ, 1 ≤ p →
          eLpNorm Z (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (Cₚ p) ∧
          eLpNorm η (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (Cₚ p * (3 : ℝ) ^ (-αFC * g))) ∧
        (∀ δ : ℝ, 0 < δ → r + (nδ δ : ℤ) ≤ m →
          P.toMeasure.real {ω | δ * (3 : ℝ) ^ (-αFC * g) < η ω} ≤
            CFC * Real.exp (-cFC * (3 : ℝ) ^ (cFC * g))) ∧
        (∀ ω, relativeCoarseEllipticity Q (Ft ω) (1 / 32) s₀ = Z ω ∧
          HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) (Ft ω) (scalarMatrix s₀) = η ω) ∧
        shellMeanDefect (shellSkewCoeffLaw P ν (stationarySkewField_neg hκ)) m = shellMeanDefect μ m := by
  obtain ⟨c, α, C, hc, hc', hα, hα', hC, Cp, hp, nδ, h⟩ :=
    fixedCutoff_decay_with_rate (d := d) hA hι
  exact ⟨c, α, C, hc, hc', hα, hα'.trans (by norm_num), hC, Cp, hp, nδ, h⟩

end SpontaneousStochasticity.Deductions.Defect
