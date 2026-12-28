module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
import SpontaneousStochasticity.Deductions.Mollified.Projection
public import SpontaneousStochasticity.BlockExpansion.Smoothed.Difference
import SpontaneousStochasticity.BlockExpansion.Smoothed.Mollified
import SpontaneousStochasticity.BlockExpansion.Smoothed.Moments
import SpontaneousStochasticity.BlockExpansion.Smoothed.Smooth
import SpontaneousStochasticity.BlockExpansion.Smoothed.Projection
import SpontaneousStochasticity.BlockExpansion.Smoothed.Equation

/-! # Local flux errors for the cutoff and for the block of new shells -/

public section

namespace SpontaneousStochasticity.Deductions.Mollified

open MeasureTheory Homogenization BlockExpansion BlockExpansion.Smoothed Grad
open Interfaces.Common Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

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

/-- A zero load leaves the product of the defect and the root energy.
The moments of order 96 and 32 give an error of order 24. -/
theorem unloaded_moment (stat : stationaryGradientsStmt)
    (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (adj : Bool) (e : Vec d)
    {ζ : Vec d → ℝ} (hζ : IsKernel ζ) {β C B K : ℝ}
    {M D : ShellSequence d → ℝ} {X : ShellSequence d → ℝ≥0∞}
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hl : ∀ᵐ ω ∂P.toMeasure, LocalBounds ζ m β ν (effectiveDiffusivity P hP m ν)
      C (M ω) (D ω) 0 (coeff ν m adj ω))
    (hD : Moment P 96 B D) (hX : Moment P 32 K X)
    (hE : ∀ᵐ ω ∂P.toMeasure,
      energy ν (effectiveDiffusivity P hP m ν) (cube 0 (m+1)) (gradient hP ν m adj e ω) ≤ X ω) :
    Moment P 24 (C * (B * K)) (fun ω =>
      fluxError ζ m (effectiveDiffusivity P hP m ν) (coeff ν m adj ω) (gradient hP ν m adj e ω) 0) := by
  have hs := (effectiveDiffusivity P hP m ν).2
  have hprod := scaled (product (p := 24) (ofReal_moment hD) hX
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB) hC
  refine dominated (error_aestronglyMeasurable stat hP ν m m adj e hζ hs) hprod ?_
  filter_upwards [hl, harmonic stat hP ν m adj e, hE] with ω hlω hw hXω
  obtain ⟨u,hu,hu'⟩ := hw (m+1)
  have H := unloaded_bound hlω hu' hu
  rw [ENNReal.ofReal_mul hC, mul_assoc] at H
  exact H.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hXω))

variable {hP : ShellLaw d γ cstar P}

/-- Subtracting the errors of the full signed coefficients leaves the
error of the difference plus the signed mollification of the new shells. -/
theorem error_difference (b : Expansion hP) (stat : stationaryGradientsStmt)
    (hγ : 0 < γ) {ζ : Vec d → ℝ} (hζ : IsKernel ζ) :
    ∀ᵐ ω ∂P.toMeasure,
      fluxError ζ b.m b.s (coeff b.ν (b.m+b.h) b.adj ω) (b.dv ω) 0 -
      fluxError ζ b.m b.s (b.a ω) (b.du ω) 0 = source b ζ ω := by
  filter_upwards [split_coeff b hγ, pinned_solution stat b.top, pinned_solution stat b.old]
    with ω he hv hu
  obtain ⟨v, _, h₁, _⟩ := hv b.m
  obtain ⟨u, _, h₂, _⟩ := hu b.m
  have hg : MemVectorL2 (cube 0 b.m) (b.dv ω) := by
    rw [Expansion.dv, ← h₁]
    exact v.grad_memVectorL2
  have hf : MemVectorL2 (cube 0 b.m) (b.du ω) := by
    rw [Expansion.du, ← h₂]
    exact u.grad_memVectorL2
  have ha := coeff_cont hP b.ν b.m b.adj ω
  change fluxError ζ b.m b.s (coeff b.ν (b.m+b.h) b.adj ω) (b.dv ω) 0 -
    fluxError ζ b.m b.s (b.a ω) (b.du ω) 0 =
    fluxError ζ b.m b.s (b.a ω) (b.dv ω - b.du ω) 0 + _
  rw [he, error_add hζ ha (increment_smooth b ω).continuous hg (s_pos b),
    error_sub hζ ha hg hf]
  exact add_sub_right_comm _ _ _

theorem aestronglyMeasurable_source (b : Expansion hP) (stat : stationaryGradientsStmt)
    (hγ : 0 < γ) {ζ : Vec d → ℝ} (hζ : IsKernel ζ) :
    AEStronglyMeasurable (source b ζ) P.toMeasure := by
  have ht := error_aestronglyMeasurable stat hP b.ν (b.m+b.h) b.m b.adj b.e hζ (s_pos b)
  have hu := error_aestronglyMeasurable stat hP b.ν b.m b.m b.adj b.e hζ (s_pos b)
  exact (ht.sub hu).congr (error_difference b stat hγ hζ)

theorem mem_two_of_moment24 {J : ShellSequence d → HilbertVec d} {C : ℝ}
    (hJ : Moment P 24 C J) : MemLp J 2 P.toMeasure :=
  (mem hJ).mono_exponent (by norm_num)

/-- The old and new equations are projected separately after smoothing.
Both use the same mollification scale and the lower diffusivity. -/
theorem project_difference (b : Expansion hP) (stat : stationaryGradientsStmt)
    (hγ : 0 < γ) {ζ : Vec d → ℝ} (hζ : IsKernel ζ) {A B : ℝ}
    (hJ : Moment P 24 A (source b ζ))
    (hOld : Moment P 24 B (fun ω => fluxError ζ b.m b.s (b.a ω) (b.du ω) 0)) :
    NegProjection P (fun ω => averaged b ζ ω 0) (source b ζ) := by
  have hu := mem_two_of_moment24 hOld
  have hn : MemLp (fun ω =>
      fluxError ζ b.m b.s (coeff b.ν (b.m+b.h) b.adj ω) (b.dv ω) 0)
      (ENNReal.ofReal 24) P.toMeasure := by
    refine ((mem hJ).add (mem hOld)).ae_eq ?_
    filter_upwards [error_difference b stat hγ hζ] with ω hω
    exact (congrArg (· + fluxError ζ b.m b.s (b.a ω) (b.du ω) 0) hω.symm).trans
      (sub_add_cancel _ _)
  have hp := project_mollified stat hP b.ν (b.m+b.h) b.m b.adj b.e hζ (s_pos b)
    (hn.mono_exponent (by norm_num))
  have hq := project_mollified stat hP b.ν b.m b.m b.adj b.e hζ (s_pos b) hu
  apply replace_projection (subtract_projection hp hq) _ (error_difference b stat hγ hζ)
  filter_upwards [equations b stat hγ] with ω hw
  obtain ⟨⟨v, _, hv⟩, w, _, hw', _⟩ := hw b.m
  have hg : MemVectorL2 (cube 0 b.m) (b.dv ω) := hv ▸ v.grad_memVectorL2
  have hf : MemVectorL2 (cube 0 b.m) (b.du ω) := by
    have hh := w.grad_memVectorL2
    rw [hw'] at hh
    have hs := hg.sub hh
    rwa [Expansion.dw, Pi.sub_apply, sub_sub_cancel] at hs
  exact (sub_sub_sub_cancel_right _ _ _).trans (smooth_sub hζ hg hf).symm

end SpontaneousStochasticity.Deductions.Mollified
