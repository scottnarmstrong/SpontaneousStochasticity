module

public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Fixed.Depth
import SpontaneousStochasticity.Fixed.DepthCharacterization
import SpontaneousStochasticity.Fixed.ShellDepth

/-! # Characterization of the shell depth on the fixed-cutoff interface -/

public section

namespace SpontaneousStochasticity.Fixed

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad Interfaces.Fixed

/-- Apply the exact least-depth characterization to the coefficient family
of a shell realization. -/
theorem fixed_isCutoffDepth_iff {d : ℕ} [NeZero d]
    (a : ShellSequence d → TriadicCoeffFamily d) (s : {v : ℝ // 0 < v})
    (r : ℤ) (α δ : ℝ) (z : Vec d) (ω : ShellSequence d) (X : ℕ∞) :
    isFixedCutoffDepth a s r α δ z ω X ↔
      X = fixedCutoffDepth r α δ (fun j => Interfaces.Defect.fixedCutoffDefect a s j z ω) := by
  let η (j : ℤ) := Interfaces.Defect.fixedCutoffDefect a s j z ω
  have h := fixedCutoffDepth_isLeast r α δ η
  change IsLeast _ X ↔ X = fixedCutoffDepth r α δ η
  exact ⟨fun hX => hX.unique h, fun hX => hX.symm ▸ h⟩

/-- The least natural depth exists uniquely, with the specified infinite
value in the absence of a finite passing gap. -/
theorem fixedCutoffDepthStmt_holds : fixedCutoffDepthStmt := by
  intro d _ γ cstar P _ ν m r κ G _ hκ hs α δ _ _ z ω
  let s : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ), hs⟩
  let X := fixedCutoffDepth r α δ (fun j =>
    Interfaces.Defect.fixedCutoffDefect (Defect.finiteRangeCoeffFamily hκ ν) s j z ω)
  refine ⟨X, (fixed_isCutoffDepth_iff _ _ _ _ _ _ _ _).mpr rfl, ?_⟩
  exact fun Y hY => (fixed_isCutoffDepth_iff _ _ _ _ _ _ _ Y).mp hY

end SpontaneousStochasticity.Fixed
