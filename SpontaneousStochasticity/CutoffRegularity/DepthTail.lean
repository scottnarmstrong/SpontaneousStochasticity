module

public import SpontaneousStochasticity.CutoffRegularity.Depth
import SpontaneousStochasticity.Model.OmegaReg.Properties
import SpontaneousStochasticity.Shell.Actions
import Algsuperdiff.Section4.Provider.Regularity.RootAssemblyParameters
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Finiteness and tails for the paper's depth -/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.Regularity
open Filter Homogenization MeasureTheory
open scoped Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem real_exp_nat_decay {a b C : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => C * Real.exp (-a * ((n : ℝ) - b))) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) - b) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-b) tendsto_natCast_atTop_atTop
  have he := Real.tendsto_exp_atBot.comp (hn.const_mul_atTop_of_neg (neg_neg_of_pos ha))
  simpa only [mul_zero, Function.comp_apply] using he.const_mul C

private theorem ae_finite_of_shifted_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℕ∞} {C alpha gamma : ℝ}
    (hC : 0 < C) (hα : alpha < 1) (hg : 0 < gamma)
    (htail : ∀ N : ℕ, μ {j | (N : ℕ∞) ≤ Y j} ≤
      ENNReal.ofReal (C * Real.exp (-((1 - alpha) ^ 2 * ((N : ℝ) - C)) / (C * gamma)))) :
    ∀ᵐ j ∂μ, Y j < ⊤ := by
  rw [ae_iff]
  simp only [lt_top_iff_ne_top, not_not]
  have hlim : Tendsto (fun N : ℕ =>
      ENNReal.ofReal (C * Real.exp (-((1 - alpha) ^ 2 * ((N : ℝ) - C)) / (C * gamma))))
      atTop (𝓝 0) := by
    have h := real_exp_nat_decay (b := C) (C := C)
      (div_pos (pow_pos (sub_pos.mpr hα) 2) (mul_pos hC hg))
    rw [← ENNReal.ofReal_zero]
    have he (N : ℕ) : -((1 - alpha) ^ 2 * ((N : ℝ) - C)) / (C * gamma) =
        -((1 - alpha) ^ 2 / (C * gamma)) * ((N : ℝ) - C) := by ring
    simp_rw [he]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun N => ?_)) zero_le
  refine (measure_mono ?_).trans (htail N)
  intro j hj
  change Y j = ⊤ at hj
  simp only [Set.mem_ofPred_eq, hj, le_top]

private theorem measure_oneSignDepth_shifted (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (kC N : ℕ) (m : ℤ) :
    P.toMeasure {j | (N : ℕ∞) ≤ minimalScaleX (oneSignDepth hP nu C1 alpha m) kC j} =
      (Cutoff.cutoffSampleLaw (CoarseObservables.cutoffABKModel P hP nu)).toMeasure
        {j | (N : ℕ∞) ≤ minimalScaleX
          (separationDepth (CoarseObservables.cutoffABKModel P hP nu) (stepOneDelta C1 alpha) m)
          kC j} := by
  let M := CoarseObservables.cutoffABKModel P hP nu
  let F := minimalScaleX (oneSignDepth hP nu C1 alpha m) kC
  let E := {j | (N : ℕ∞) ≤ F j}
  have hE : MeasurableSet E :=
    (measurable_minimalScaleX (measurable_oneSignDepth hP nu C1 alpha m) kC)
      MeasurableSet.of_discrete
  have hmem : ∀ᵐ j ∂(Cutoff.cutoffSampleLaw M).toMeasure, j.1 ∈ OmegaReg d gamma := by
    have hmap := Cutoff.map_cutoffSampleLaw_val M
    have hm := (Model.omegaReg_properties P hP).1
    apply (ae_map_iff measurable_subtype_coe.aemeasurable hm).mp
    rw [hmap]
    exact (mem_ae_iff_prob_eq_one hm).2 (Model.omegaReg_properties P hP).2.1
  change P.toMeasure E = _
  rw [show P.toMeasure = Measure.map (Subtype.val : Cutoff.CutoffSample d → ShellSequence d)
    (Cutoff.cutoffSampleLaw M).toMeasure from (Cutoff.map_cutoffSampleLaw_val M).symm,
    Measure.map_apply measurable_subtype_coe hE]
  apply measure_congr
  filter_upwards [hmem] with j hj
  change ((N : ℕ∞) ≤ minimalScaleX (oneSignDepth hP nu C1 alpha m) kC j.1) = _
  have he : Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos ⟨j.1, hj⟩ = j :=
    Subtype.ext rfl
  simp only [minimalScaleX, oneSignDepth, dite_eq_left hj, he]

private theorem oneSignDepth_tail (d : ℕ) (cstar : ℝ) (hcs : 0 < cstar)
    (kC : ℕ) (hkC : 11 ≤ kC) (C1 : ℝ) (hC1 : 2 ≤ C1) :
    ∃ C gamma0 : ℝ, 1 ≤ C ∧ 0 < gamma0 ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P), gamma ≤ gamma0 →
        ∀ (nu : {v : ℝ // 0 < v}) (alpha : ℝ), 0 < alpha →
          alpha ≤ 1 - C * Real.sqrt gamma → ∀ (m : ℤ) (N : ℕ),
          P.toMeasure {j | (N : ℕ∞) ≤ minimalScaleX (oneSignDepth hP nu C1 alpha m) kC j} ≤
            ENNReal.ofReal (C * Real.exp (-((1 - alpha) ^ 2 * ((N : ℝ) - C)) / (C * gamma))) := by
  obtain ⟨gamma0, C0, hg0, hC0, hbase⟩ :=
    step_two_minimalScaleX d cstar hcs kC (by omega) C1 hC1
  let C := max C0 ((kC : ℝ) + 4)
  have hC0C : C0 ≤ C := le_max_left _ _
  have hkC4 : (kC : ℝ) + 4 ≤ C := le_max_right _ _
  have hC : 1 ≤ C := by linarith only [hkC4, Nat.cast_nonneg (α := ℝ) kC]
  refine ⟨C, gamma0, hC, hg0, ?_⟩
  intro gamma P hP hgamma nu alpha hα hαC m N
  let M := CoarseObservables.cutoffABKModel P hP nu
  have hg := M.shellPrefix.gamma_pos
  by_cases hN : N ≤ kC + 4
  · have hNC : (N : ℝ) ≤ C := by
      exact (by exact_mod_cast hN : (N : ℝ) ≤ (kC : ℝ) + 4).trans hkC4
    exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr (one_le_shifted_exp hC hg hNC))
  · obtain ⟨Z, _, hgood, _, htail, _⟩ := hbase M
      (CoarseObservables.cutoffABKModel_cstar P hP nu) hgamma alpha hα
      (alphaRange_of_mono_const hC0C hαC) m
    rw [measure_oneSignDepth_shifted]
    refine le_trans (measure_mono_ae ?_) ((htail N).trans
      (minimalScaleTail_ofReal_mono_const hC0 hC0C hg))
    filter_upwards [hgood] with j hj hNj
    have hdom := separationDepth_le_of_windows M (stepOneDelta C1 alpha) m j hj
    have hY : (N : ℕ∞) ≤ max 1 (Z j) + ((kC + 3 : ℕ) : ℕ∞) := by
      change (N : ℕ∞) ≤
        minimalScaleX (separationDepth M (stepOneDelta C1 alpha) m) kC j at hNj
      rw [minimalScaleX_eq_add_cast] at hNj
      exact hNj.trans (add_le_add_left hdom _)
    rw [← max_add_add_right, le_max_iff] at hY
    rcases hY with hsmall | hlarge
    · norm_cast at hsmall
      omega
    · simpa only [Set.mem_ofPred_eq, minimalScaleX_eq_add_cast] using hlarge

/-- After fixing the common Step 1 parameters, the paper's signed depth has
a full event and the exponential tail, uniformly in the viscosity and cube. -/
theorem cutoffDepth_full_tail (d : ℕ) (cstar : ℝ) (hcs : 0 < cstar)
    (kC : ℕ) (hkC : 11 ≤ kC) (C1 : ℝ) (hC1 : 2 ≤ C1) :
    ∃ C gamma0 : ℝ, 1 ≤ C ∧ 0 < gamma0 ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P), gamma ≤ gamma0 →
        ∀ (nu : {v : ℝ // 0 < v}) (alpha : ℝ), 0 < alpha →
          alpha ≤ 1 - C * Real.sqrt gamma → ∀ (m : ℤ) (y : Vec d),
          P.toMeasure (cutoffDepthEvent hP nu C1 alpha m y) = 1 ∧
            ∀ N : ℕ, P.toMeasure {j | N ≤ cutoffDepth hP nu C1 alpha kC m y j} ≤
              ENNReal.ofReal (C * Real.exp (-((1 - alpha) ^ 2 * ((N : ℝ) - C)) / (C * gamma))) := by
  obtain ⟨C0, gamma0, hC0, hg0, hone⟩ := oneSignDepth_tail d cstar hcs kC hkC C1 hC1
  let C := 2 * C0
  have hC0pos : 0 < C0 := zero_lt_one.trans_le hC0
  have hC0C : C0 ≤ C := by dsimp [C]; linarith only [hC0]
  have hC : 1 ≤ C := hC0.trans hC0C
  refine ⟨C, gamma0, hC, hg0, ?_⟩
  intro gamma P hP hga nu alpha hα hαC m y
  let M := CoarseObservables.cutoffABKModel P hP nu
  have hg := M.shellPrefix.gamma_pos
  have hα1 : alpha < 1 := hαC.trans_lt (sub_lt_self _ (mul_pos
    (zero_lt_one.trans_le hC) (Real.sqrt_pos.mpr hg)))
  let Z := oneSignDepth hP nu C1 alpha m
  let X := minimalScaleX Z kC
  let t := ShellField.translateSequence y
  let s := ShellField.negateSequence ∘ t
  have ht : MeasurePreserving t P.toMeasure P.toMeasure := Shell.measurePreserving_translate hP y
  have hs : MeasurePreserving s P.toMeasure P.toMeasure :=
    (Shell.measurePreserving_negate hP).comp ht
  have htail := hone hP hga nu alpha hα (alphaRange_of_mono_const hC0C hαC) m
  have hfinite : ∀ᵐ j ∂P.toMeasure, Z j < ⊤ := by
    filter_upwards [ae_finite_of_shifted_tail hC0pos hα1 hg htail] with j hj
    exact (le_minimalScaleX Z kC j).trans_lt hj
  have hlift (f : ShellSequence d → ShellSequence d)
      (hf : MeasurePreserving f P.toMeasure P.toMeasure) :
      ∀ᵐ j ∂P.toMeasure, Z (f j) < ⊤ := by
    exact hf.quasiMeasurePreserving.tendsto_ae.eventually hfinite
  refine ⟨(mem_ae_iff_prob_eq_one (measurableSet_cutoffDepthEvent hP nu C1 alpha m y)).1 ?_, ?_⟩
  · filter_upwards [hlift t ht, hlift s hs] with j hj hj'
    exact ⟨hj, hj'⟩
  intro N
  let A := {j | (N : ℕ∞) ≤ X j}
  let T := C0 * Real.exp (-((1 - alpha) ^ 2 * ((N : ℝ) - C0)) / (C0 * gamma))
  have hA : MeasurableSet A :=
    (measurable_minimalScaleX (measurable_oneSignDepth hP nu C1 alpha m) kC)
      MeasurableSet.of_discrete
  have hT : 0 ≤ T := mul_nonneg hC0pos.le (Real.exp_pos _).le
  have hsubset : {j | N ≤ cutoffDepth hP nu C1 alpha kC m y j} ⊆ t ⁻¹' A ∪ s ⁻¹' A := by
    intro j hj
    have hh : (N : ℕ∞) ≤ (cutoffDepth hP nu C1 alpha kC m y j : ℕ∞) :=
      Nat.cast_le.mpr hj
    change (N : ℕ∞) ≤ ((if Z (t j) < ⊤ ∧ Z (s j) < ⊤ then
      max (Z (t j)).toNat (Z (s j)).toNat + kC + 3 else kC + 3 : ℕ) : ℕ∞) at hh
    change (N : ℕ∞) ≤ X (t j) ∨ (N : ℕ∞) ≤ X (s j)
    by_cases h : Z (t j) < ⊤ ∧ Z (s j) < ⊤
    · have hmax : max (Z (t j)).toNat (Z (s j)).toNat + kC + 3 =
          max ((Z (t j)).toNat + kC + 3) ((Z (s j)).toNat + kC + 3) := by
        rw [max_add_add_right, max_add_add_right]
      rw [ite_eq_left h, hmax] at hh
      rcases le_max_iff.mp (Nat.cast_le.mp hh) with hp | hm
      · left
        exact (Nat.cast_le.mpr hp).trans (by push_cast; dsimp [X, minimalScaleX]; gcongr; exact ENat.natCast_toNat_le_self _)
      · right
        exact (Nat.cast_le.mpr hm).trans (by push_cast; dsimp [X, minimalScaleX]; gcongr; exact ENat.natCast_toNat_le_self _)
    · rw [ite_eq_right h] at hh
      left
      rw [show X (t j) = Z (t j) + ((kC + 3 : ℕ) : ℕ∞) from
        minimalScaleX_eq_add_cast Z kC (t j)]
      exact hh.trans le_add_self
  have hrw : 2 * T = C * Real.exp (-((1 - alpha) ^ 2 * ((N : ℝ) - C0)) / (C0 * gamma)) := by
    simp only [T, C, mul_assoc]
  calc
    _ ≤ P.toMeasure (t ⁻¹' A ∪ s ⁻¹' A) := measure_mono hsubset
    _ ≤ P.toMeasure (t ⁻¹' A) + P.toMeasure (s ⁻¹' A) := measure_union_le _ _
    _ = P.toMeasure A + P.toMeasure A := by
      rw [ht.measure_preimage hA.nullMeasurableSet, hs.measure_preimage hA.nullMeasurableSet]
    _ ≤ ENNReal.ofReal T + ENNReal.ofReal T := add_le_add (htail N) (htail N)
    _ = ENNReal.ofReal (2 * T) := by rw [← ENNReal.ofReal_add hT hT, two_mul]
    _ ≤ _ := by
      rw [hrw]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (zero_lt_one.trans_le hC).le)
      have he : -((1 - alpha) ^ 2 * ((N : ℝ) - C0)) / (C0 * gamma) =
          (1 - alpha) ^ 2 / gamma * (1 - (N : ℝ) / C0) := by field_simp; ring
      have he' : -((1 - alpha) ^ 2 * ((N : ℝ) - C)) / (C * gamma) =
          (1 - alpha) ^ 2 / gamma * (1 - (N : ℝ) / C) := by field_simp; ring
      rw [he, he']
      gcongr

end SpontaneousStochasticity.CutoffRegularity
