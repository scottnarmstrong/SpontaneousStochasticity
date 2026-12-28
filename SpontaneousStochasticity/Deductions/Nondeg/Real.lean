module

public import SpontaneousStochasticity.Deductions.Nondeg.Transport

/-! # The real multiplier and invariant scalar subspaces -/

public section

namespace SpontaneousStochasticity.Deductions.Nondeg

open MeasureTheory Homogenization TranslationSpectral Riesz EuclideanProjection Filter
  Algsuperdiff.Probability.Stationary
open scoped ENNReal Topology ComplexInnerProductSpace ComplexConjugate

noncomputable section
open BoundedContinuousFunction

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [AddAction (Vec d) Ω] [MeasurableConstVAdd (Vec d) Ω] [VAddInvariantMeasure (Vec d) Ω μ]
variable [ContinuousOrbits d μ]

@[expose] def realEntry (i j : Fin d) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (Complex.reCLM.compLpL 2 μ).comp
    (((entry i j).restrictScalars ℝ).comp (Complex.ofRealCLM.compLpL 2 μ))

theorem realEntry_apply (i j : Fin d) (f : Lp ℝ 2 μ) :
    realEntry i j f = Complex.reCLM.compLpL 2 μ (entry i j (Complex.ofRealCLM.compLpL 2 μ f)) :=
  rfl

omit [ContinuousOrbits d μ] in
private theorem scalar_orbit (f : Lp ℝ 2 μ) (x : Freq d) (z : ℂ) :
    let w := z • U x (Complex.ofRealCLM.compLpL 2 μ f)
    Complex.reCLM.compLpL 2 μ w = z.re • koopman x.ofLp f ∧
    Complex.imCLM.compLpL 2 μ w = z.im • koopman x.ofLp f := by
  let g := koopman x.ofLp f
  let w := z • U x (Complex.ofRealCLM.compLpL 2 μ f)
  have he : w =ᵐ[μ] fun ω => z * (g ω : ℂ) := by
    filter_upwards [Lp.coeFn_smul z (U x (Complex.ofRealCLM.compLpL 2 μ f)),
      Complex.ofRealCLM.coeFn_compLpL g] with ω hw hg
    rw [show w ω = _ from hw]
    change z * (koopman x.ofLp (Complex.ofRealCLM.compLpL 2 μ f)) ω = _
    rw [← shift_comp]
    exact congrArg (z * ·) hg
  constructor
  · apply Lp.ext
    filter_upwards [he, Complex.reCLM.coeFn_compLpL w, Lp.coeFn_smul z.re g] with ω h h₁ h₂
    exact h₁.trans ((congrArg Complex.reCLM h).trans ((show Complex.reCLM (z * (g ω : ℂ)) = z.re * g ω by simp).trans h₂.symm))
  · apply Lp.ext
    filter_upwards [he, Complex.imCLM.coeFn_compLpL w, Lp.coeFn_smul z.im g] with ω h h₁ h₂
    exact h₁.trans ((congrArg Complex.imCLM h).trans ((show Complex.imCLM (z * (g ω : ℂ)) = z.im * g ω by simp).trans h₂.symm))

/-- The calculus preserves every closed subspace containing all shifts of the input. -/
theorem realEntry_mem (i j : Fin d) (f : Lp ℝ 2 μ)
    (S : Submodule ℝ (Lp ℝ 2 μ)) [S.HasOrthogonalProjection]
    (h : ∀ x : Vec d, koopman x f ∈ S) : realEntry i j f ∈ S := by
  let T := Complex.reCLM.compLpL 2 μ
  let v := Complex.ofRealCLM.compLpL 2 μ f
  rw [← S.starProjection_eq_self_iff]
  apply tendsto_nhds_unique ((S.starProjection.continuous.comp T.continuous).tendsto _ |>.comp
    (entry_limit i j v))
  refine ((T.continuous.tendsto _).comp (entry_limit i j v)).congr ?_
  intro n
  have hi := integrable_orbit (regularizedRieszKernel n i j).integrable v
  dsimp only [Function.comp_apply]
  rw [← T.integral_comp_comm hi, ← S.starProjection.integral_comp_comm (T.integrable_comp hi)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => Eq.symm (S.starProjection_eq_self_iff.mpr ?_)
  rw [show T (regularizedRieszKernel n i j x • U x v) = _ from
    (scalar_orbit f x (regularizedRieszKernel n i j x)).1]
  exact S.smul_mem _ (h _)

/-- The real multiplier has the same symbol under a Fourier intertwiner. -/
theorem real_transport (i j : Fin d) (f : Lp ℝ 2 μ)
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 (volume : Measure (Freq d)))
    (c : ℝ) (hc : c ≠ 0)
    (h : ∀ x : Freq d, T (koopman x.ofLp f) =ᵐ[volume]
      fun ξ => innerProbChar x (c • ξ) * T f ξ) :
    T (realEntry i j f) =ᵐ[volume] fun ξ => (euclideanGradientSymbol ξ i j : ℂ) * T f ξ := by
  let A := T.comp (Complex.reCLM.compLpL 2 μ)
  let B := T.comp (Complex.imCLM.compLpL 2 μ)
  let L := A + Complex.I • B
  have he (g : Lp ℝ 2 μ) : L (Complex.ofRealCLM.compLpL 2 μ g) = T g := by
    have hr : Complex.reCLM.compLpL 2 μ (Complex.ofRealCLM.compLpL 2 μ g) = g := by
      apply Lp.ext
      filter_upwards [Complex.reCLM.coeFn_compLpL (Complex.ofRealCLM.compLpL 2 μ g),
        Complex.ofRealCLM.coeFn_compLpL g] with ω h₁ h₂
      exact h₁.trans (congrArg Complex.reCLM h₂)
    have hi : Complex.imCLM.compLpL 2 μ (Complex.ofRealCLM.compLpL 2 μ g) = 0 := by
      apply Lp.ext
      filter_upwards [Complex.imCLM.coeFn_compLpL (Complex.ofRealCLM.compLpL 2 μ g),
        Complex.ofRealCLM.coeFn_compLpL g, Lp.coeFn_zero ℝ 2 μ] with ω h₁ h₂ h₃
      exact h₁.trans ((congrArg Complex.imCLM h₂).trans h₃.symm)
    simp only [L, A, B, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, hr, hi, map_zero, smul_zero, add_zero]
  let v := Complex.ofRealCLM.compLpL 2 μ f
  have hv : L v = T f := he f
  have hl (x : Freq d) (z : ℂ) : L (z • U x v) = z • T (koopman x.ofLp f) := by
    obtain ⟨hr, hi⟩ := scalar_orbit f x z
    change T (Complex.reCLM.compLpL 2 μ (z • U x v)) +
      Complex.I • T (Complex.imCLM.compLpL 2 μ (z • U x v)) = _
    unfold v
    rw [hr, hi, map_smul, map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ) z.re,
      RCLike.real_smul_eq_coe_smul (K := ℂ) z.im,
      smul_smul, ← add_smul]
    exact congrArg (fun w : ℂ => w • T (koopman x.ofLp f))
      ((congrArg ((z.re : ℂ) + ·) (mul_comm Complex.I (z.im : ℂ))).trans z.re_add_im)
  have ht := transport i j v L c hc (by
    intro x z
    rw [hl, hv]
    filter_upwards [Lp.coeFn_smul z (T (koopman x.ofLp f)), h x] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul, mul_assoc])
  rw [hv, ← entry_real i j f, he] at ht
  exact ht

end

end SpontaneousStochasticity.Deductions.Nondeg
