module

public import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Fixed.DepthInterface
import SpontaneousStochasticity.Fixed.UniformDepthTail
import SpontaneousStochasticity.Fixed.ShellDepth

/-! # The common cutoff depth and its stretched-exponential tail -/

public section

namespace SpontaneousStochasticity.Deductions.Slopes

open Homogenization MeasureTheory Grad Interfaces.Fixed Fixed
open scoped ENNReal

/-- At the shared defect parameters, every positive testing threshold
has a uniform stretched-exponential depth bound on the admitted class. -/
theorem exists_defect_and_depth_parameters (hdefect : Interfaces.Defect.fcDefectStmt)
    (d : ℕ) [NeZero d] (A : ℝ) (hA : 1 ≤ A) :
    ∃ (c α C : ℝ) (Cp : ℝ → ℝ) (nδ : ℝ → ℤ),
      Interfaces.Defect.fcDefectAt d A 4 c α C Cp nδ ∧
      ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, 0 < D ∧
        ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d γ cstar P)
          {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
          (ν : {v : ℝ // 0 < v}) (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
          (hs : 0 < shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ)),
          Defect.IsFixedCutoffClass P κ ν r A 4 c →
          ∀ X, fixedCutoffDepthPropertiesAt hκ ν α δ c D
            ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ), hs⟩ X := by
  obtain ⟨c, α, C, Cp, nδ, H⟩ := hdefect d A 4 hA (by norm_num)
  refine ⟨c, α, C, Cp, nδ, H, ?_⟩
  obtain ⟨hc, _, hC, _, hdef⟩ := H
  intro δ hδ
  obtain ⟨D, hD, htail⟩ := exists_fixedCutoffDepth_uniform_tail hc.1 hC.le (nδ δ).toNat
  refine ⟨D, hD, ?_⟩
  intro γ cstar P hP κ r ν hκ hs hclass X hX
  let s : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ), hs⟩
  let a := Defect.finiteRangeCoeffFamily hκ ν
  let η (z : Vec d) (ω : ShellSequence d) (j : ℤ) := Interfaces.Defect.fixedCutoffDefect a s j z ω
  let X₀ z ω := fixedCutoffDepth r α δ (η z ω)
  have he : X = X₀ := funext fun z => funext fun ω =>
    (fixed_isCutoffDepth_iff a s r α δ z ω _).mp (hX z ω)
  have hgeom := fixed_finiteRange_depth_geometry hκ ν r s α δ
  rw [he]
  refine ⟨hgeom.1, hgeom.2.1, ?_, ?_⟩
  · intro Xt ht
    funext z ω
    have hh := (fixed_isCutoffDepth_iff (Defect.finiteRangeCoeffFamily (stationarySkewField_neg hκ) ν)
      s r α δ z ω _).mp (ht z ω)
    exact hh.trans (hgeom.2.2 z ω)
  · intro z k
    have hδtail := ((hdef γ cstar P hP κ ν r).2.1 δ hδ).1 hclass hκ hs
    have hT (l : ℕ) (hl : (nδ δ).toNat ≤ l) :
        P.toMeasure {ω | δ * (3 : ℝ) ^ (-α * (l : ℝ)) < η z ω (r + (l : ℤ))} ≤
          ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ (c * (l : ℝ)))) := by
      have hh := hδtail (r + (l : ℤ)) (by omega) (by omega) z
      simp only [add_sub_cancel_left, Int.cast_natCast] at hh
      rw [← ENNReal.ofReal_toReal (measure_ne_top P.toMeasure _)]
      exact ENNReal.ofReal_le_ofReal hh
    have hh := htail P.toMeasure r α δ (η z) hT k
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rwa [ENNReal.toReal_ofReal (mul_nonneg hD.le (Real.exp_nonneg _))] at ht

end SpontaneousStochasticity.Deductions.Slopes
