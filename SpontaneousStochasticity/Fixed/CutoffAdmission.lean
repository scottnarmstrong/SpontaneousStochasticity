module

public import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Composite.CutoffOwnScale
import SpontaneousStochasticity.Defect.ClassTranspose
import SpontaneousStochasticity.Defect.FieldGauges
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Algsuperdiff.Section4.Provider.GoodEvents.Translate
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Gauge.Cutoff
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public

/-! # Admission of the pure cutoff to the finite-range class -/

public section

namespace SpontaneousStochasticity.Fixed

open Algsuperdiff.Section3 Homogenization Homogenization.Book.Ch02 MeasureTheory
open Blocks CoarseObservables Grad
open scoped ENNReal

/-- At each cutoff, the literal ABK family and the retained-shell family
give the same relative ellipticity on the regular samples. -/
private theorem fixed_cutoff_ellipticity_transport {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (r : ℤ) {t : ℝ} (ht : 0 < t) (p : ℝ≥0∞) :
    let M := cutoffABKModel P hP ν
    let hκ := retainedShellSum_cutoff_isStationarySkewField hP r
    let s := effectiveDiffusivity P hP r ν
    eLpNorm (fun ω => relativeCoarseEllipticity (originCube d r)
      (Defect.finiteRangeCoeffFamily hκ ν ω) t s) p P.toMeasure =
    eLpNorm (fun ω => relativeCoarseEllipticity (originCube d r)
      (Cutoff.coefficientCutoffTriadicCoeffFamily M r ω) t s) p (Cutoff.cutoffSampleLaw M).toMeasure := by
  intro M hκ s
  let Q := originCube d r
  let Z ω := relativeCoarseEllipticity Q (Defect.finiteRangeCoeffFamily hκ ν ω) t s
  have hm := Defect.finiteCutoff_ellipticity_aestronglyMeasurable hκ ν Q ht s
  let T : Cutoff.CutoffSample d → ShellSequence d := Subtype.val
  have hT : MeasurePreserving T (Cutoff.cutoffSampleLaw M).toMeasure P.toMeasure :=
    ⟨measurable_subtype_coe, Cutoff.map_cutoffSampleLaw_val M⟩
  have hreg := (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).mpr
    (Model.omegaReg_measure_eq_one P hP)
  change eLpNorm Z p P.toMeasure = _
  rw [← eLpNorm_comp_measurePreserving hm hT]
  apply eLpNorm_congr_ae
  filter_upwards [hT.quasiMeasurePreserving.ae hreg] with ω hw
  let j : OmegaReg d γ := ⟨ω.1, hw⟩
  have hg : 0 < γ := M.shellPrefix.gamma_pos
  have he : Gauge.cutoffSampleOfOmegaReg hg j = ω := Subtype.ext rfl
  have hE : TriadicCoeffFamily.AEEq (Defect.finiteRangeCoeffFamily hκ ν (T ω))
      (Cutoff.coefficientCutoffTriadicCoeffFamily M r ω) := by
    intro R
    apply Filter.Eventually.of_forall
    intro x
    change ν.1 • (1 : Mat d) + retainedShellSum r ∅ ∅ ω.1 x =
      Cutoff.coefficientCutoff M.nu r ω x
    rw [retainedShellSum_eq_abk_cutoff hg j r x, he, Cutoff.coefficientCutoff_apply]
    rfl
  change relativeCoarseEllipticity Q (Defect.finiteRangeCoeffFamily hκ ν (T ω)) t s =
    relativeCoarseEllipticity Q (Cutoff.coefficientCutoffTriadicCoeffFamily M r ω) t s
  unfold relativeCoarseEllipticity
  rw [LambdaSq_eq_ofAEEq hE, lambdaSq_eq_ofAEEq hE]

/-- At the pure cutoff, a uniform moment envelope is chosen first.
Every positive mean-defect threshold is then attained by decreasing the
disorder, simultaneously for both orientations. -/
theorem exists_fixed_cutoff_admission (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ c : ℝ, 0 < c → ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
      ∀ (ν : {v : ℝ // 0 < v}) (r : ℤ),
        Defect.IsFixedCutoffClass P (fun ω x => retainedShellSum r ∅ ∅ ω x) ν r A 4 c ∧
        Defect.IsFixedCutoffClass P (fun ω x => -retainedShellSum r ∅ ∅ ω x) ν r A 4 c := by
  obtain ⟨C, γ₁, hC, hγ₁, hγ₁', h⟩ := Composite.cutoff_fields_own_scale d cstar hcstar
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro c hc
  let γ₀ := min γ₁ (c / C)
  have hsmall : γ₁ ≤ 1 / 32 := by linarith only [hγ₁']
  refine ⟨γ₀, lt_min hγ₁ (div_pos hc hC), (min_le_left _ _).trans hsmall, ?_⟩
  intro γ hγ hγ₀ P hP ν r
  have H (p : ℝ) (hp : 1 ≤ p) :=
    h γ hγ (hγ₀.trans (min_le_left _ _)) P hP r ν false 0 p hp
  let hκ := retainedShellSum_cutoff_isStationarySkewField hP r
  let s := effectiveDiffusivity P hP r ν
  have hclass : Defect.IsFixedCutoffClass P (fun ω x => retainedShellSum r ∅ ∅ ω x)
      ν r (max 1 C) 4 c := by
    apply (Defect.retainedCutoff_mem_fixedCutoffClass_iff hP ν r _ _ _).mpr
    refine ⟨⟨Defect.finiteCutoff_ellipticity_aestronglyMeasurable hκ ν _ (by norm_num) s, ?_⟩, ?_⟩
    · intro p hp
      rw [fixed_cutoff_ellipticity_transport hP ν r (by norm_num : (0 : ℝ) < 1 / 64)]
      have hm := (H p hp).2.2.2
      change eLpNorm (fun ω => relativeCoarseEllipticity (originCube d r)
        (Cutoff.coefficientCutoffTriadicCoeffFamily (cutoffABKModel P hP ν) r
          (Cutoff.translateCutoffSample 0 ω)) (1 / 64) s) _ _ ≤ _ at hm
      simp only [Algsuperdiff.Section4.Provider.GoodEvents.translateCutoffSample_zero] at hm
      have hCmul : C * p ^ (4 : ℝ) ≤ max 1 C * p ^ (4 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith only [hp]) _)
      refine le_trans hm ?_
      apply ENNReal.ofReal_le_ofReal
      rwa [← Real.rpow_natCast]
    · exact (H 1 le_rfl).2.2.1.trans
        ((mul_comm C γ).trans_le ((le_div_iff₀ hC).mp (hγ₀.trans (min_le_right _ _))))
  exact ⟨hclass, Defect.finiteCutoff_class_neg.mpr hclass⟩

end SpontaneousStochasticity.Fixed
