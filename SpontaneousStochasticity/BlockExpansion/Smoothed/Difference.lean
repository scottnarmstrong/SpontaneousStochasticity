module

public import SpontaneousStochasticity.BlockExpansion.Smoothed.Size
import SpontaneousStochasticity.BlockExpansion.Smoothed.Equation
import SpontaneousStochasticity.BlockExpansion.Smoothed.Measurable
import SpontaneousStochasticity.BlockExpansion.Smoothed.Mollified
import SpontaneousStochasticity.BlockExpansion.Smoothed.Smooth
import SpontaneousStochasticity.BlockExpansion.Smoothed.Moments
import SpontaneousStochasticity.BlockExpansion.Smoothed.Projection
import SpontaneousStochasticity.BlockExpansion.Smoothed.Top

/-! # The projected difference and its two local bounds -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.Smoothed

open MeasureTheory Homogenization Grad Interfaces.Common
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Algsuperdiff.Section4.Support
open scoped Matrix.Norms.Elementwise

variable {hP : ShellLaw d γ cstar P} (b : Expansion hP)

noncomputable abbrev source (ζ : Vec d → ℝ) (ω : ShellSequence d) :=
  b.J ζ b.dw ω + orientation b.adj • b.newFlux ζ b.dv ω

noncomputable abbrev averaged (ζ : Vec d → ℝ) (ω : ShellSequence d) :=
  smooth ζ b.m (b.dw ω)

variable {ζ : Vec d → ℝ}

private theorem abs_orient (a : Bool) (x : HilbertVec d) : ‖orientation a • x‖ₑ = ‖x‖ₑ := by
  cases a <;> simp [orientation]

theorem source_le {β C M D : ℝ} (hC : 0 < C) (hD : 0 ≤ D)
    {ω : ShellSequence d} (h : LocalBounds ζ b.m β b.ν b.s C M D 0 (b.a ω))
    (hf : Pairing.pairingHolderSeminormOn (closure (b.Q 5)) (1-β) (HilbertVec.ofVec ∘ b.load b.v ω) < ∞)
    {w : H1Function (b.Q 1)} (hw : w.grad = b.dw ω)
    (he : IsDivFormWeakSolutionOn (b.a ω) _ w (b.load b.v ω)) :
    ‖source b ζ ω‖ₑ ≤
      ENNReal.ofReal (C * ratio d) * (ENNReal.ofReal D * initial b β ω) +
      ENNReal.ofReal C * ((1 + ENNReal.ofReal D * ENNReal.ofReal D) * load b β ω) +
      ‖b.newFlux ζ b.dv ω‖ₑ := by
  have hsub : b.Q 1 ⊆ b.Q 5 := cube_mono (by omega)
  have hh := h.2.1 w _ ⟨(holder_mono (closure_mono hsub) _ _).trans_lt hf, he⟩
  rw [hw] at hh
  unfold source
  refine (enorm_add_le _ _).trans (add_le_add (hh.trans ?_) (abs_orient _ _).le)
  refine add_le_add ?_ ?_
  · have hl := (energy_small b.m b.ν b.s (b.dw ω)).trans (mul_le_mul' le_rfl (energy_le b β ω))
    refine (mul_le_mul' le_rfl hl).trans_eq ?_
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hC.le]
    ac_rfl
  · refine (mul_le_mul' le_rfl (load_mono hsub _ _ _ _)).trans_eq ?_
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add zero_le_one (sq_nonneg _),
      ENNReal.ofReal_one, ENNReal.ofReal_pow hD, pow_two, mul_assoc]

theorem local_le {β C M D : ℝ}
    {ω : ShellSequence d} (h : LocalBounds ζ b.m β b.ν b.s C M D 0 (b.a ω))
    (hf : Pairing.pairingHolderSeminormOn (closure (b.Q 5)) (1-β)
      (HilbertVec.ofVec ∘ b.load b.v ω) < ∞)
    {w : H1Function (b.Q 5)} (hc : Continuous (b.w ω)) (hw : w.toFun = b.w ω)
    (hg : w.grad = b.dw ω) (he : IsDivFormWeakSolutionOn (b.a ω) _ w (b.load b.v ω)) :
    b.Y β 3 b.w b.dw (b.load b.v) ω ≤ ENNReal.ofReal M *
      (spatialL2 (b.Q 4) (averaged b ζ ω) +
        ENNReal.ofReal D * initial b β ω + load b β ω) := by
  have hh := h.2.2 3 (Or.inr rfl) w _ ⟨hf,he⟩
  refine (interior_le b β hc hw hg hh).trans ?_
  rw [hg]
  exact mul_le_mul' le_rfl (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl
    (energy_le b β ω))) le_rfl)

end SpontaneousStochasticity.BlockExpansion.Smoothed
