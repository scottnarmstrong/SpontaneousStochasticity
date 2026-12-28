module

public import Mathlib.Analysis.Distribution.Sobolev
import SpontaneousStochasticity.Energyform.WeakCompactness
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # Weak convergence of the Bessel gradients of strong L² approximations -/

public section

namespace SpontaneousStochasticity.Domain

open Filter LineDeriv MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap Topology ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A uniformly bounded sequence of Bessel representatives of a directional
derivative has the unique weak limit given by the derivative of the strong
L² limit of the primitives. -/
private theorem domain_tendsto_weak_bessel_derivative (s : ℝ) (e : E)
    (u : ℕ → (Lp (α := E) ℂ 2 volume)) (u₀ : (Lp (α := E) ℂ 2 volume)) (hu : Tendsto u atTop (𝓝 u₀))
    (v : ℕ → (Lp (α := E) ℂ 2 volume)) (v₀ : (Lp (α := E) ℂ 2 volume))
    (hv : ∀ n, (besselPotential E ℂ) s (lineDerivOp e (Lp.toTemperedDistributionCLM ℂ volume 2 (u n))) = Lp.toTemperedDistributionCLM ℂ volume 2 (v n))
    (hv₀ : (besselPotential E ℂ) s (lineDerivOp e (Lp.toTemperedDistributionCLM ℂ volume 2 u₀)) = Lp.toTemperedDistributionCLM ℂ volume 2 v₀)
    (C : ℝ) (hC : ∀ n, ‖v n‖ ≤ C) (L : (Lp (α := E) ℂ 2 volume) →L[ℝ] ℝ) :
    Tendsto (fun n => L (v n)) atTop (𝓝 (L v₀)) := by
  let : InnerProductSpace ℝ (Lp (α := E) ℂ 2 volume) := InnerProductSpace.rclikeToReal ℂ (Lp (α := E) ℂ 2 volume)
  apply tendsto_of_subseq_tendsto
  intro τ hτ
  obtain ⟨V, σ, hσ, hweak⟩ :=
    Energyform.exists_energyform_hilbert_weakSubsequence (fun n => v (τ n)) C (fun n => hC (τ n))
  have he : Lp.toTemperedDistributionCLM ℂ volume 2 V = Lp.toTemperedDistributionCLM ℂ volume 2 v₀ := by
    ext φ
    let T := (besselPotential E ℂ) s ∘L lineDerivOpCLM ℂ 𝓢'(E, ℂ) e ∘L (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2)
    let ev : 𝓢'(E, ℂ) →L[ℂ] ℂ := PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ
    have hstrong := ((ev.comp T).continuous.tendsto u₀).comp (hu.comp (hτ.comp hσ.tendsto_atTop))
    have hpair (P : ℂ →L[ℝ] ℝ) : P (ev (Lp.toTemperedDistributionCLM ℂ volume 2 v₀)) = P (ev (Lp.toTemperedDistributionCLM ℂ volume 2 V)) := by
      have hw := hweak (P.comp ((ev.comp (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2)).restrictScalars ℝ))
      have hs := (P.continuous.tendsto _).comp hstrong
      change Tendsto (fun n => P (ev (T (u (τ (σ n)))))) atTop (𝓝 (P (ev (T u₀)))) at hs
      rw [show T u₀ = Lp.toTemperedDistributionCLM ℂ volume 2 v₀ from hv₀] at hs
      apply tendsto_nhds_unique _ hw
      exact hs.congr fun n => congrArg (fun z => P (ev z)) (hv (τ (σ n)))
    exact (Complex.ext (hpair Complex.reCLM) (hpair Complex.imCLM)).symm
  have he' : V = v₀ := (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot :
    Function.Injective ((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2)).toLinearMap) he
  exact ⟨σ, he' ▸ hweak L⟩

/-- Bounded weak Bessel gradients can be paired with strongly convergent
test representatives. -/
theorem domain_tendsto_bessel_gradient_inner (s : ℝ) (e : E)
    (u : ℕ → (Lp (α := E) ℂ 2 volume)) (u₀ : (Lp (α := E) ℂ 2 volume)) (hu : Tendsto u atTop (𝓝 u₀))
    (v : ℕ → (Lp (α := E) ℂ 2 volume)) (v₀ : (Lp (α := E) ℂ 2 volume))
    (hv : ∀ n, (besselPotential E ℂ) s (lineDerivOp e (Lp.toTemperedDistributionCLM ℂ volume 2 (u n))) = Lp.toTemperedDistributionCLM ℂ volume 2 (v n))
    (hv₀ : (besselPotential E ℂ) s (lineDerivOp e (Lp.toTemperedDistributionCLM ℂ volume 2 u₀)) = Lp.toTemperedDistributionCLM ℂ volume 2 v₀)
    (C : ℝ) (hC : ∀ n, ‖v n‖ ≤ C)
    (p : ℕ → (Lp (α := E) ℂ 2 volume)) (p₀ : (Lp (α := E) ℂ 2 volume)) (hp : Tendsto p atTop (𝓝 p₀)) :
    Tendsto (fun n => ⟪v n, p n⟫) atTop (𝓝 ⟪v₀, p₀⟫) := by
  have hfixed : Tendsto (fun n => ⟪v n, p₀⟫) atTop (𝓝 ⟪v₀, p₀⟫) := by
    let F : (Lp (α := E) ℂ 2 volume) →L[ℝ] ℂ := (innerSL ℂ p₀).restrictScalars ℝ
    have hr := domain_tendsto_weak_bessel_derivative s e u u₀ hu v v₀ hv hv₀ C hC
      (Complex.reCLM.comp F)
    have hi := domain_tendsto_weak_bessel_derivative s e u u₀ hu v v₀ hv hv₀ C hC
      (Complex.imCLM.comp F)
    have h := (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp (hr.prodMk_nhds hi)
    have hF : Tendsto (fun n => F (v n)) atTop (𝓝 (F v₀)) := by
      change Tendsto (fun n => Complex.equivRealProdCLM.symm
        (Complex.reCLM (F (v n)), Complex.imCLM (F (v n)))) atTop
        (𝓝 (Complex.equivRealProdCLM.symm (Complex.reCLM (F v₀), Complex.imCLM (F v₀)))) at h
      simpa only [show ∀ z : ℂ, (Complex.reCLM z, Complex.imCLM z) = Complex.equivRealProdCLM z
        from fun _ => rfl, ContinuousLinearEquiv.symm_apply_apply] using h
    have h := (Complex.continuous_conj.tendsto _).comp hF
    change Tendsto (fun n => (starRingEnd ℂ) ⟪p₀, v n⟫) atTop
      (𝓝 ((starRingEnd ℂ) ⟪p₀, v₀⟫)) at h
    simpa only [inner_conj_symm] using h
  have herr : Tendsto (fun n => ⟪v n, p n - p₀⟫) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hn := ((hp.sub (tendsto_const_nhds (x := p₀))).norm.const_mul C)
    simp only [sub_self, norm_zero, mul_zero] at hn
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hn
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have h := herr.add hfixed
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using h

end SpontaneousStochasticity.Domain
