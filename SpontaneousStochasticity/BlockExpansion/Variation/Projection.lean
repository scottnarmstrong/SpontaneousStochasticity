module

public import SpontaneousStochasticity.BlockExpansion.Variation.Moments
import SpontaneousStochasticity.Compare.Estimates
import Algsuperdiff.Section3.Provider.Stream.LargeCubeLinfty

/-! # The signed projection of the new shells -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.Variation

open MeasureTheory Homogenization Grad Pairing Interfaces.Common Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

open Compare Algsuperdiff.Section3.Provider.Stream

variable (b : Expansion hP)

noncomputable abbrev forcing :=
  comparisonUpperForcing hP b.ν b.m b.h 0 b.e b.unit

theorem forcing_eq :
    ⇑(forcing b) =ᵐ[P.toMeasure] fun ω => HilbertVec.ofVec (matVecMul (b.H ω 0) b.e) :=
  ae_comparisonUpperForcing hP b.ν b.m b.h 0 b.e b.unit

theorem shift_forcing (x : Vec d) :
    ⇑(comparisonPullback hP x (forcing b)) =ᵐ[P.toMeasure]
      fun ω => HilbertVec.ofVec (matVecMul (b.H ω x) b.e) := by
  refine (ae_comparisonPullback hP x (forcing b)).trans ?_
  filter_upwards [(Shell.measurePreserving_translate hP x).quasiMeasurePreserving.ae
    (forcing_eq b)] with ω hω
  have ht : b.H (ShellField.translateSequence x ω) 0 = b.H ω x := by
    unfold Expansion.H increment Blocks.normalizedUpperBlock
    exact congrArg (_ • ·) ((finiteShellIncrement_translateShellSeq x ω (b.m + 0)
      (b.m + b.h) 0).trans (by rw [zero_add]))
  exact hω.trans (by rw [ht])

theorem sign_norm (a : Bool) : ‖orientation a‖ = 1 := by cases a <;> simp [orientation]

/-- The projected slope uses only evaluations of the increment shells. -/
theorem q_meas (hr : stationaryRieszStmt) (hd : 2 ≤ d) :
    @AEStronglyMeasurable _ _ _ (Shell.restrictionSigma (Set.Ioc b.m (b.m + b.h)) Set.univ)
      _ (⇑b.q) P.toMeasure := by
  let V := lpMeas (HilbertVec d) ℝ
    (Shell.restrictionSigma (Set.Ioc b.m (b.m + b.h)) Set.univ) 2 P.toMeasure
  apply (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).mp
  unfold Expansion.q comparisonUpperForcing
  rw [map_smul, map_sum, add_zero]
  apply V.smul_mem
  apply V.smul_mem
  refine Submodule.sum_mem _ fun k hk => ?_
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  obtain ⟨f, hf, he⟩ := (((hr d hd).1 γ cstar P hP).2.2.2 k b.e b.unit).1
  exact ⟨f, hf.mono (Shell.restrictionSigma_mono
    (Set.singleton_subset_iff.mpr (Finset.mem_Ioc.mp hk)) (Set.Subset.refl _)), he⟩

theorem q_mean : (∫ ω, b.q ω ∂P.toMeasure) = 0 := by
  apply integral_eq_zero_of_mem_shellPotentialSpace hP
    (m := ⟨MeasurableSpace.pi, le_rfl⟩)
  exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)

/-- The sign does not change the full sum of single-shell variances. -/
theorem q_variance :
    ‖b.q‖ ^ 2 = comparisonVariance P hP b.ν b.m b.h 0 := by
  rw [Expansion.q, norm_smul, norm_neg, sign_norm, one_mul]
  exact comparisonVariance_eq_norm_sq hP b.ν b.m b.h 0 b.e b.unit

/-- Operator norm estimate on random fields at a fixed exponent. -/
def ProjectionEstimate (d : ℕ) (p C : ℝ) : Prop :=
  ∀ (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
    ∀ F : ShellGradientL2 P, MemLp (⇑F) (ENNReal.ofReal p) P.toMeasure →
      let G := comparisonProjection P F
      MemLp (⇑G) (ENNReal.ofReal p) P.toMeasure ∧
      eLpNorm (⇑G) (ENNReal.ofReal p) P.toMeasure ≤
        ENNReal.ofReal C * eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure

variable {p C A : ℝ}

theorem projected (hP : ShellLaw d γ cstar P) (hC : 0 ≤ C) (h : ProjectionEstimate d p C)
    (F : ShellGradientL2 P) {Y : ShellSequence d → ℝ≥0∞}
    (hy : Bound P p A Y) (hle : ∀ᵐ ω ∂P.toMeasure, ‖F ω‖ₑ ≤ Y ω) :
    Moment P p (C * A) (⇑(comparisonProjection P F)) := by
  have hf := hy.dominate (Lp.aestronglyMeasurable F) hle
  unfold Moment
  rw [ENNReal.ofReal_mul hC]
  exact (h γ cstar P hP F (mem hf)).2.trans (mul_le_mul_right hf _)

theorem signed_moment {F : ShellGradientL2 P} (a : Bool) (hf : Moment P p A (⇑F)) :
    Moment P p A (⇑((-orientation a) • F)) := by
  unfold Moment
  rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul, ← ofReal_norm,
    norm_neg, sign_norm, ENNReal.ofReal_one, one_mul]
  exact hf

theorem q_diff_eq (x : Vec d) :
    (fun ω => shellRealization b.q ω x - b.q ω) =ᵐ[P.toMeasure]
      ⇑((-orientation b.adj) • comparisonProjection P
        (comparisonPullback hP x (forcing b) - forcing b)) := by
  rw [map_sub, comparisonProjection_pullback, smul_sub, ← map_smul]
  exact ((ae_comparisonPullback hP x b.q).symm.sub (Filter.EventuallyEq.refl _ _)).trans
    (Lp.coeFn_sub _ _).symm

theorem error_eq {ζ : Vec d → ℝ} (F : ShellGradientL2 P)
    (hf : (fun ω => smooth ζ b.m (b.dw ω) 0) =ᵐ[P.toMeasure] ⇑(-comparisonProjection P F)) :
    (fun ω => smooth ζ b.m (b.dw ω) 0 - b.q ω) =ᵐ[P.toMeasure]
      ⇑(-comparisonProjection P (F - orientation b.adj • forcing b)) := by
  rw [map_sub, map_smul, neg_sub', ← neg_smul]
  exact (hf.sub (Filter.EventuallyEq.refl _ _)).trans (Lp.coeFn_sub _ _).symm

end SpontaneousStochasticity.BlockExpansion.Variation
