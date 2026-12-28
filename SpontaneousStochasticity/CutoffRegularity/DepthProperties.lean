module

public import SpontaneousStochasticity.CutoffRegularity.LiteralMeasurable
import Algsuperdiff.Section4.Provider.Regularity.RootAssemblyParameters

/-! # The common-depth part of the cutoff regularity proposition -/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.Regularity Homogenization MeasureTheory

/-- After Step 1, any regularity constant above the tail threshold admits
a disorder threshold with the required square-root cap. The event, covariance
and tails are for the literal depth. -/
theorem literalCutoffDepth_properties (d : ℕ) (cstar : ℝ) (hcs : 0 < cstar)
    (kC : ℕ) (hkC : 11 ≤ kC) (C1 : ℝ) (hC1 : 2 ≤ C1) :
    ∃ Ctail : ℝ, 1 ≤ Ctail ∧
      ∀ Creg : ℝ, Ctail ≤ Creg →
        ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
          ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
            (hP : ShellLaw d gamma cstar P), gamma ≤ gamma0 →
            ∀ (nu : {v : ℝ // 0 < v}) (alpha : ℝ), 0 < alpha →
              alpha ≤ 1 - Creg * Real.sqrt gamma → ∀ (m : ℤ) (y : Vec d),
              let X := literalCutoffDepth hP nu C1 alpha kC m
              let E := literalCutoffDepthEvent hP nu C1 alpha m y
              MeasurableSet E ∧ P.toMeasure E = 1 ∧ Measurable (X y) ∧
                (∀ (v : Vec d) (j : ShellSequence d), X (y + v) j = X y (ShellField.translateSequence v j)) ∧
                ∀ N : ℕ, P.toMeasure {j | N ≤ X y j} ≤
                  ENNReal.ofReal (Creg * Real.exp
                    (-((1 - alpha) ^ 2 * ((N : ℝ) - Creg)) / (Creg * gamma))) := by
  obtain ⟨Ctail, g, hCtail, hg, htail⟩ := literalCutoffDepth_full_tail d cstar hcs kC hkC C1 hC1
  refine ⟨Ctail, hCtail, fun Creg hCreg => ?_⟩
  have hCpos : 0 < Creg := zero_lt_one.trans_le (hCtail.trans hCreg)
  let a := (4 * Creg)⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos (by norm_num) hCpos)
  let gamma0 := min g (min (1 / 32 : ℝ) (a ^ 2))
  have hg0 : 0 < gamma0 := lt_min hg (lt_min (by norm_num) (sq_pos_of_pos ha))
  have hle : gamma0 ≤ a ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hroot := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq ha.le] at hroot
  have hcap : Creg * Real.sqrt gamma0 ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left hroot hCpos.le).trans_eq ?_
    dsimp only [a]
    field_simp
  refine ⟨gamma0, hg0, (min_le_right _ _).trans (min_le_left _ _), hcap, ?_⟩
  intro gamma P hP hγ nu alpha hα hαC m y
  have hgpos : 0 < gamma := (CoarseObservables.cutoffABKModel P hP nu).shellPrefix.gamma_pos
  obtain ⟨hfull, hbound⟩ := htail hP (hγ.trans (min_le_left _ _)) nu alpha hα
    (alphaRange_of_mono_const hCreg hαC) m y
  exact ⟨measurableSet_literalCutoffDepthEvent hP nu C1 alpha m y, hfull,
    measurable_literalCutoffDepth hP nu C1 alpha kC m y,
    literalCutoffDepth_translate hP nu C1 alpha kC m y,
    fun N => (hbound N).trans
      (minimalScaleTail_ofReal_mono_const (zero_lt_one.trans_le hCtail) hCreg hgpos)⟩

end SpontaneousStochasticity.CutoffRegularity
