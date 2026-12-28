module

public import SpontaneousStochasticity.EuclideanProjection.Symbol
public import SpontaneousStochasticity.Grad.BoundedSolve
public import SpontaneousStochasticity.TranslationSpectral.BoundedCalculus
public import SpontaneousStochasticity.TranslationSpectral.ShellResolution
public import Algsuperdiff.Probability.StationaryValueProjection

/-! # Euclidean and stationary Riesz projection interfaces -/

public section

namespace SpontaneousStochasticity.Interfaces.Riesz

open MeasureTheory Homogenization EuclideanProjection TranslationSpectral
open Algsuperdiff.Frozen.Assumptions (ShellField)
open scoped ENNReal EuclideanProjection

/-- The extension of the Euclidean gradient projection agrees with its action on L² on the common
domain. -/
@[expose] def isEuclideanGradientProjectionLp (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (R : Lp (HilbertVec d) p (volume : Measure (Vec d)) →L[ℝ]
      Lp (HilbertVec d) p (volume : Measure (Vec d))) : Prop :=
  ∀ (f : Lp (HilbertVec d) p (volume : Measure (Vec d))) (g : SpatialVectorL2 d),
    f =ᵐ[volume] g → R f =ᵐ[volume] euclideanGradientProjection d g

/-- Existence and uniqueness of the Euclidean projection on Lᵖ. -/
@[expose] def euclideanGradientProjectionLpExistsUniqueStmt : Prop :=
  ∀ (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ d → 2 ≤ p → p ≤ 64 →
    ∃! R, isEuclideanGradientProjectionLp d p R

/-- The norm of the Euclidean projection, for every exponent in the interval, is bounded by the norm
at the endpoint. -/
@[expose] def stationaryRieszEuclideanStmt : Prop :=
  euclideanGradientProjectionLpExistsUniqueStmt ∧
  ∀ (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p ≤ 64 →
    ∀ R, isEuclideanGradientProjectionLp d p R → ‖R‖ ≤ ‖euclideanGradientProjection64 hd‖

/-- The componentwise spectral integral of the symbol, on complexified scalar L² coordinates. -/
@[expose] noncomputable def stationaryRieszSymbolEntry {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (i j : Fin d) : Lp ℂ 2 P.toMeasure →L[ℂ] Lp ℂ 2 P.toMeasure :=
  unitaryBoundedMultiplier (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
    (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
    (fun ξ => (euclideanGradientSymbol ξ i j : ℂ))
    (Complex.continuous_ofReal.measurable.comp <| by
      exact ((PiLp.continuous_apply 2 _ i).measurable.mul
        (PiLp.continuous_apply 2 _ j).measurable).div (continuous_norm.measurable.pow_const 2))
    (M := 1) (fun ξ => by
      rw [Complex.norm_real, euclideanGradientSymbol]
      by_cases hξ : ξ = 0
      · simp [hξ]
      · rw [norm_div, norm_mul, norm_pow, Real.norm_of_nonneg (norm_nonneg ξ),
          div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hξ)), one_mul, sq]
        exact mul_le_mul (PiLp.norm_apply_le ξ i) (PiLp.norm_apply_le ξ j)
          (norm_nonneg _) (norm_nonneg _))

/-- The orthogonal projection onto the closed space of stationary gradients. -/
@[expose] noncomputable def stationaryRieszProjection {d : ℕ}
    (P : ProbabilityMeasure (ShellSequence d)) :
    Grad.ShellGradientL2 P →L[ℝ] Grad.ShellGradientL2 P :=
  (Grad.shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection

/-- Lemma 4.4(i), (ii): the symbol of the projection in coordinates, and the invariance of every
shift-invariant sub-σ-algebra. -/
@[expose] def stationaryRieszSymbolStmt : Prop :=
  ∀ (d : ℕ) (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d γ cstar P),
    let coord := fun i : Fin d =>
      (Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)).compLpL 2 P.toMeasure
    (∀ (F : Grad.ShellGradientL2 P) (i : Fin d),
      coord i (stationaryRieszProjection P F) =
        ∑ j : Fin d, stationaryRieszSymbolEntry hP i j (coord j F)) ∧
    ∀ (G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}),
      (∀ x : Vec d, @Measurable _ _ G.1 G.1 (ShellField.translateSequence x)) →
      ∀ F : Grad.ShellGradientL2 P,
        F ∈ lpMeas (HilbertVec d) ℝ G.1 2 P.toMeasure →
        stationaryRieszProjection P F ∈ lpMeas (HilbertVec d) ℝ G.1 2 P.toMeasure

/-- Lemma 4.4(iv): the projection of a shell field, with (J4) read as a statement on the projection
onto stationary gradients. -/
@[expose] def stationaryRieszShellMomentStmt : Prop :=
  ∀ (d : ℕ) (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d γ cstar P →
    ∀ (k : ℤ) (e : Vec d), Book.Ch02.vecNorm e = 1 →
      let f := fun ω : ShellSequence d => ShellField.originForcing e (ShellField.forgetShell (ω k))
      ∃ (hf : MemLp f 2 P.toMeasure),
        ‖stationaryRieszProjection P (hf.toLp f)‖ ^ 2 =
          (3 : ℝ) ^ (2 * γ * (k : ℝ)) * cstar * Real.log 3

/-- Lemma 4.4: the symbol, the invariance of sub-σ-algebras, the transfer of the Euclidean Lᵖ
bounds, and the shell fields. -/
@[expose] def stationaryRieszStmt : Prop :=
  stationaryRieszSymbolStmt ∧
  (∀ (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d γ cstar P →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p ≤ 64 →
    ∀ (f : Grad.ShellGradientL2 P), MemLp (⇑f) p P.toMeasure →
      let Rf := stationaryRieszProjection P f
      MemLp (⇑Rf) p P.toMeasure ∧
        eLpNorm (⇑Rf) p P.toMeasure ≤
          ‖euclideanGradientProjection64 hd‖ₑ * eLpNorm (⇑f) p P.toMeasure ∧
      ∀ C : ℝ,
        (∀ g : EuclideanProjection.SpatialVectorL2 d, MemLp (⇑g) p volume →
          eLpNorm (⇑(euclideanGradientProjection d g)) p volume ≤
            ENNReal.ofReal C * eLpNorm (⇑g) p volume) →
        eLpNorm (⇑Rf) p P.toMeasure ≤ ENNReal.ofReal C * eLpNorm (⇑f) p P.toMeasure) ∧
  stationaryRieszShellMomentStmt

end SpontaneousStochasticity.Interfaces.Riesz
