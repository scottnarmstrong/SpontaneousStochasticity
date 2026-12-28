module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
import SpontaneousStochasticity.BlockExpansion.Smoothed.Projection
import SpontaneousStochasticity.BlockExpansion.Smoothed.Moments
import SpontaneousStochasticity.BlockExpansion.Smoothed.Smooth
import SpontaneousStochasticity.BlockExpansion.Smoothed.Top
import SpontaneousStochasticity.CutoffRegularity.Regularity

/-! # Mollification at the cutoff scale -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Smoothed

open MeasureTheory Homogenization Grad Interfaces.Common
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Pairing Algsuperdiff.Section4.Support Compare

theorem exact_representative {U : Set (Vec d)} (u : H1Function U)
    {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : u.toFun =ᵐ[volume.restrict U] v) (hg : u.grad =ᵐ[volume.restrict U] g) :
    ∃ w : H1Function U, w.toFun = v ∧ w.grad = g := by
  have hm : GradMemL2On U g := fun i =>
    (u.gradMemL2 i).ae_eq (hg.mono fun _ hx => congrFun hx i)
  have hw : HasWeakGradientOn U v g := by
    intro i φ hφ hc hs
    refine Eq.trans ?_ ((u.hasWeakGradient i φ hφ hc hs).trans ?_)
    · exact integral_congr_ae (hv.mono fun x hx => by dsimp only; rw [hx])
    · exact congrArg Neg.neg (integral_congr_ae (hg.mono fun x hx => by dsimp only; rw [hx]))
  exact ⟨⟨v, g, u.memL2.ae_eq hv, hm, hw⟩, rfl, rfl⟩

theorem zero_holder (U : Set (Vec d)) (β : ℝ) :
    pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ (0 : Vec d → Vec d)) = 0 := by
  simp only [pairingHolderSeminormOn, Function.comp_apply, Pi.zero_apply, sub_self,
    norm_zero, zero_div, ENNReal.ofReal_zero]
  change (⨆ x ∈ U, ⨆ y ∈ U, ⨆ _ : x ≠ y, (⊥ : ℝ≥0∞)) = ⊥
  simp only [iSup_bot]

theorem riesz_bound (riesz : stationaryRieszStmt) (d : ℕ) (hd : 2 ≤ d) :
    ∃ L : ℝ, 0 < L ∧ ∀ (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ cstar P → ∀ F : ShellGradientL2 P, MemLp (⇑F) 24 P.toMeasure →
      eLpNorm (⇑(comparisonProjection P F)) 24 P.toMeasure ≤
        ENNReal.ofReal L * eLpNorm (⇑F) 24 P.toMeasure := by
  obtain ⟨L, hL, H⟩ := (riesz d hd).2 24 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at H
  exact ⟨L, hL, fun γ c P hP F hF => (H γ c P hP F hF).2⟩

private theorem unloaded_bound {ζ : Vec d → ℝ} {m : ℤ} {β ν s C M D : ℝ}
    {a : CoeffField d} (h : LocalBounds ζ m β ν s C M D 0 a)
    {u : H1Function (cube (0 : Vec d) (m+1))}
    (hu : IsDivFormWeakSolutionOn a _ u 0) {g : Vec d → Vec d}
    (hg : u.grad =ᵐ[volume.restrict (cube 0 (m+1))] g) :
    ‖fluxError ζ m s a g 0‖ₑ ≤ ENNReal.ofReal (C * D) * energy ν s (cube 0 (m+1)) g := by
  obtain ⟨w, _, hw⟩ := exact_representative u (Filter.EventuallyEq.refl _ _) hg
  have he : Loaded a β w 0 := by
    refine ⟨by rw [zero_holder]; exact ENNReal.zero_lt_top, fun φ => ?_⟩
    rw [← hu φ]
    exact integral_congr_ae (hg.mono fun x hx => by simp only [hw, hx])
  have H := h.2.1 w 0 he
  rw [hw, loadSize, zero_holder, mul_zero, mul_zero, add_zero] at H
  exact H

theorem transport {ζ : Vec d → ℝ} (hζ : IsKernel ζ) (hP : ShellLaw d γ cstar P)
    (m : ℤ) (g : ShellSequence d → Vec d → Vec d)
    (hg : ∀ ω x y, g (Algsuperdiff.Frozen.Assumptions.ShellField.translateSequence x ω) y =
      g ω (y + x)) (e : HilbertVec d) {B : ℝ}
    (h : Moment P 24 B (fun ω => smooth ζ m (g ω) 0 - e)) (x : Vec d) :
    Moment P 24 B (fun ω => smooth ζ m (g ω) x - e) := by
  unfold Moment
  simp_rw [shift hζ m g hg x]
  exact (eLpNorm_comp_measurePreserving (mem h).aestronglyMeasurable
    (Shell.measurePreserving_translate hP x)).le.trans h

theorem projected_measurable {X Y : ShellSequence d → HilbertVec d}
    (h : NegProjection P X Y) : AEStronglyMeasurable Y P.toMeasure := by
  obtain ⟨F,hF,_⟩ := h
  exact (Lp.aestronglyMeasurable F).congr hF

end SpontaneousStochasticity.BlockExpansion.Smoothed

namespace SpontaneousStochasticity.BlockExpansion
open Smoothed MeasureTheory Homogenization Interfaces.Common
open scoped ENNReal

end SpontaneousStochasticity.BlockExpansion
