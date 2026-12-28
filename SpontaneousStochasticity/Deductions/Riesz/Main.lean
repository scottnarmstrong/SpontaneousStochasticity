module

public import SpontaneousStochasticity.Deductions.Riesz.Printed
public import SpontaneousStochasticity.Interfaces.Riesz
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
import SpontaneousStochasticity.BlockExpansion.Stationary.Projection
import SpontaneousStochasticity.BlockExpansion.Smoothed.Mollified
import SpontaneousStochasticity.Riesz.EuclideanNormComparison
import SpontaneousStochasticity.Riesz.RealCoordinates
import SpontaneousStochasticity.Riesz.MatrixMultiplier
import SpontaneousStochasticity.Riesz.MultiplierReality
import SpontaneousStochasticity.Riesz.InvariantPotential
import SpontaneousStochasticity.Riesz.ProjectedShellMoment

/-! # The stationary projection of Lemma 4.4 -/

public section

namespace SpontaneousStochasticity.Deductions.Riesz

open SpontaneousStochasticity.Riesz MeasureTheory Homogenization EuclideanProjection
open TranslationSpectral Filter
open scoped ENNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Grad

private theorem stationarySymbol : Interfaces.Riesz.stationaryRieszSymbolStmt := by
  intro d γ cstar P hP
  have hSymbol := rieszComplexCoordinate_shellPotentialProjection hP
  refine ⟨fun F i => ?_, fun m hm _ hF => shellPotentialProjection_mem_lpMeas hP m hm hF⟩
  have hc (j : Fin d) (G : Lp (HilbertVec d) 2 P.toMeasure) :
      (Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) j)).compLpL
        2 P.toMeasure G = rieszComplexCoordinate j G :=
    Lp.ext ((ContinuousLinearMap.coeFn_compLpL _ G).trans (ae_rieszComplexCoordinate j G).symm)
  simp only [hc]
  refine (hSymbol F i).trans ?_
  simp only [shellGradientMultiplier, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.proj_apply]
  rfl

private theorem stationaryShellMoment : Interfaces.Riesz.stationaryRieszShellMomentStmt := by
  intro d γ cstar P hP k e he
  have hMoment := shellPotentialProjection_shellForcing_norm_sq_eq hP k e he
  have hAE := ae_shellForcingL2 hP k e he
  have hf := (Lp.memLp (shellForcingL2 hP k e he)).ae_eq hAE
  have hEq := Lp.ext (hAE.trans hf.coeFn_toLp.symm)
  exact ⟨hf, hEq ▸ hMoment⟩

/-- Lemma 4.4. The stationary multiplier and shell moment, and transference
of the finite-order Euclidean estimate after subtracting the mean. -/
@[expose] def stationaryRieszPrintedStmt : Prop :=
  Interfaces.Riesz.stationaryRieszSymbolStmt ∧
  (∀ (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d γ cstar P →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p < ∞ →
    ∀ (f : Grad.ShellGradientL2 P), MemLp (⇑f) p P.toMeasure →
      let Rf := Interfaces.Riesz.stationaryRieszProjection P f
      MemLp (⇑Rf) p P.toMeasure ∧
        (p ≤ 64 → eLpNorm (⇑Rf) p P.toMeasure ≤
          (2 * ‖euclideanGradientProjection64 hd‖ₑ) * eLpNorm (⇑f) p P.toMeasure) ∧
      ∀ C : ℝ,
        (∀ g : EuclideanProjection.SpatialVectorL2 d, MemLp (⇑g) p volume →
          eLpNorm (⇑(euclideanGradientProjection d g)) p volume ≤
            ENNReal.ofReal C * eLpNorm (⇑g) p volume) →
        eLpNorm (⇑Rf) p P.toMeasure ≤ (2 * ENNReal.ofReal C) * eLpNorm (⇑f) p P.toMeasure) ∧
  Interfaces.Riesz.stationaryRieszShellMomentStmt

/-- The stationary estimate, with the factor two from the subtraction of the mean. -/
theorem stationaryRieszPrintedStmt_holds : stationaryRieszPrintedStmt := by
  refine ⟨stationarySymbol, ?_, stationaryShellMoment⟩
  intro d hd γ cstar P hP p _ h2 hfin f hf
  have hp := hfin.ne
  have h2' : (2 : ℝ) ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp h2
  rw [← ENNReal.ofReal_toReal hp] at hf ⊢
  obtain ⟨hMem, hBound⟩ := printedProjection hd hP h2' f hf
  refine ⟨hMem, ?_, ?_⟩
  · intro h64
    have h64' : p.toReal ≤ 64 := by
      have hh : p ≤ 64 := by simpa only [ENNReal.ofReal_toReal hp] using h64
      simpa using ENNReal.toReal_mono (by simp : (64 : ℝ≥0∞) ≠ ∞) hh
    exact hBound.trans (mul_le_mul_left (mul_le_mul_right
      (euclideanGradientProjectionLpNorm_le_norm64 hd h2' h64') 2) _)
  · intro C hC
    exact hBound.trans (mul_le_mul_left (mul_le_mul_right
      (euclideanGradientProjectionLpNorm_le hC) 2) _)

/-- The estimate at order 64, in terms of the Euclidean norm at the endpoint. -/
theorem printedProjection64
    (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P)
    (F : Lp (HilbertVec d) 2 P.toMeasure) (hF : MemLp (⇑F) 64 P.toMeasure) :
    let Q := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
    MemLp (⇑(Q F)) 64 P.toMeasure ∧
      eLpNorm (⇑(Q F)) 64 P.toMeasure ≤
        (2 * ‖euclideanGradientProjection64 hd‖ₑ) * eLpNorm (⇑F) 64 P.toMeasure := by
  let : Fact (1 ≤ (64 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h := stationaryRieszPrintedStmt_holds.2.1 d hd gamma cstar P hP
    64 (by norm_num) (by simp) F hF
  exact ⟨h.1, h.2.1 le_rfl⟩

open BlockExpansion Compare

/-- Lemma 4.4. The stationary gradient projection commutes with shifts and
invariant conditional expectations. Its finite Lᵖ bounds are uniform in
the law, and the projected force has the prescribed shell moment. -/
theorem stationaryRiesz : BlockExpansion.stationaryRieszStmt :=
  BlockExpansion.stationaryRiesz

/-- The order 24 estimate for the mollified equations of Lemma 4.15 and Proposition 5.1. -/
theorem projection24 (d : ℕ) (hd : 2 ≤ d) :
    ∃ L : ℝ, 0 < L ∧ ∀ (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ cstar P → ∀ F : ShellGradientL2 P, MemLp (⇑F) 24 P.toMeasure →
      eLpNorm (⇑(comparisonProjection P F)) 24 P.toMeasure ≤
        ENNReal.ofReal L * eLpNorm (⇑F) 24 P.toMeasure := by
  exact Smoothed.riesz_bound stationaryRiesz d hd

/-- The order 12 estimate for the first variation. -/
theorem projection12 (d : ℕ) (hd : 2 ≤ d) :
    ∃ L : ℝ, 0 < L ∧ ∀ (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ cstar P → ∀ F : ShellGradientL2 P, MemLp (⇑F) 12 P.toMeasure →
      eLpNorm (⇑(comparisonProjection P F)) 12 P.toMeasure ≤
        ENNReal.ofReal L * eLpNorm (⇑F) 12 P.toMeasure := by
  obtain ⟨C, hC, h⟩ := (stationaryRiesz d hd).2 12 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at h
  exact ⟨C, hC, fun γ c P hP F hF => (h γ c P hP F hF).2⟩

end SpontaneousStochasticity.Deductions.Riesz
