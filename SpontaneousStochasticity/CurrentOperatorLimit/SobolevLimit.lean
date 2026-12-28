module

public import Mathlib.Analysis.Distribution.Sobolev
import SpontaneousStochasticity.Flux.WeakCompactness
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Closed Bessel-potential norm bounds under strong L² convergence -/

public section

namespace SpontaneousStochasticity.CurrentOperatorLimit

open Filter MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap Topology InnerProductSpace

/-- A uniformly bounded sequence of Bessel potentials has a weakly
convergent subsequence. Strong convergence of the underlying functions
identifies its weak limit and preserves the exact norm bound. -/
theorem exists_besselPotential_limit_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (s : ℝ) (u : ℕ → Lp ℂ 2 (volume : Measure E))
    (v : ℕ → Lp ℂ 2 (volume : Measure E)) (U : Lp ℂ 2 (volume : Measure E))
    (hu : Tendsto u atTop (𝓝 U))
    (hv : ∀ n, besselPotential E ℂ s (u n : 𝓢'(E, ℂ)) = v n)
    (C : ℝ) (hC : ∀ n, ‖v n‖ ≤ C) :
    ∃ V : Lp ℂ 2 (volume : Measure E),
      besselPotential E ℂ s (U : 𝓢'(E, ℂ)) = V ∧ ‖V‖ ≤ C := by
  let H := Lp ℂ 2 (volume : Measure E)
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨V, φ, hφ, hweak⟩ :=
    Flux.exists_flux_weaklyConvergent_subsequence v C hC
  refine ⟨V, ?_, ?_⟩
  · ext ψ
    let B := besselPotential E ℂ s
    let T := Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
    let ev : 𝓢'(E, ℂ) →L[ℂ] ℂ := PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ ψ
    have hstrong := ((ev.comp (B.comp T)).continuous.tendsto U).comp
      (hu.comp hφ.tendsto_atTop)
    have hseq (n : ℕ) : ev (B (T (u (φ n)))) = ev (T (v (φ n))) :=
      congrArg ev (hv (φ n))
    have hweakPart (P : ℂ →L[ℝ] ℝ) :
        Tendsto (fun n => P (ev (T (v (φ n))))) atTop (𝓝 (P (ev (T V)))) :=
      hweak (P.comp ((ev.comp T).restrictScalars ℝ))
    have heq (P : ℂ →L[ℝ] ℝ) : P (ev (B (T U))) = P (ev (T V)) := by
      apply tendsto_nhds_unique _ (hweakPart P)
      exact ((P.continuous.tendsto _).comp hstrong).congr fun n => congrArg P (hseq n)
    exact Complex.ext (heq Complex.reCLM) (heq Complex.imCLM)
  · let L : H →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ V).restrictScalars ℝ)
    have hL (w : H) : L w = (inner ℂ V w).re :=
      rfl
    have hb (n : ℕ) : L (v (φ n)) ≤ ‖V‖ * C := by
      rw [hL]
      exact (re_inner_le_norm (𝕜 := ℂ) _ _).trans
        (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    have hh := le_of_tendsto' (hweak L) hb
    have hh' : ‖V‖ * ‖V‖ ≤ ‖V‖ * C :=
      (inner_self_eq_norm_mul_norm (𝕜 := ℂ) V).symm.le.trans ((hL V).symm.le.trans hh)
    rcases eq_or_lt_of_le (norm_nonneg V) with hzero | hpos
    · exact hzero.symm.trans_le ((norm_nonneg (v 0)).trans (hC 0))
    · exact le_of_mul_le_mul_left hh' hpos

end SpontaneousStochasticity.CurrentOperatorLimit
