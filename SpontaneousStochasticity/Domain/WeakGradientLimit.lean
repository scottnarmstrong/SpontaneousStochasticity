module

public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Energyform.WeakCompactness
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The subcritical gradient bound under strong L² approximation -/

public section

namespace SpontaneousStochasticity.Domain

open Filter LineDeriv MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]

local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ

/-- A uniform square-sum bound for the Bessel representatives of finitely
many directional derivatives passes to the strong L² limit. One common
weak subsequence preserves the joint bound. -/
theorem domain_gradient_bessel_limit (s : ℝ) (e : ι → E)
    (u : ℕ → L²) (u₀ : L²) (hu : Tendsto u atTop (𝓝 u₀))
    (v : ℕ → ι → L²) (hv : ∀ n i, B s (lineDerivOp (e i) (ι₂ (u n))) = ι₂ (v n i))
    (C : ℝ) (hC : ∀ n, Real.sqrt (∑ i, ‖v n i‖ ^ 2) ≤ C) :
    ∃ V : ι → L², (∀ i, B s (lineDerivOp (e i) (ι₂ u₀)) = ι₂ (V i)) ∧
      Real.sqrt (∑ i, ‖V i‖ ^ 2) ≤ C := by
  let H := PiLp 2 (fun _ : ι => L²)
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let v' (n : ℕ) : H := WithLp.toLp 2 (v n)
  have hnorm (n : ℕ) : ‖v' n‖ ≤ C := by
    rw [PiLp.norm_eq_of_L2]
    exact hC n
  obtain ⟨V, σ, hσ, hweak⟩ := Energyform.exists_energyform_hilbert_weakSubsequence v' C hnorm
  refine ⟨WithLp.ofLp V, fun i => ?_, ?_⟩
  · ext φ
    let T := ι₂
    let L := B s ∘L lineDerivOpCLM ℂ 𝓢'(E, ℂ) (e i) ∘L T
    let ev : 𝓢'(E, ℂ) →L[ℂ] ℂ := PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ
    let pr : H →L[ℂ] L² := PiLp.proj _ _ i
    have hstrong := ((ev.comp L).continuous.tendsto u₀).comp (hu.comp hσ.tendsto_atTop)
    have hpair (P : ℂ →L[ℝ] ℝ) : P (ev (L u₀)) = P (ev (T (pr V))) := by
      have hw := hweak (P.comp (((ev.comp T).comp pr).restrictScalars ℝ))
      have hs := (P.continuous.tendsto _).comp hstrong
      apply tendsto_nhds_unique _ hw
      exact hs.congr fun n => congrArg (fun z => P (ev z)) (hv (σ n) i)
    exact Complex.ext (hpair Complex.reCLM) (hpair Complex.imCLM)
  · let test : H →L[ℝ] ℝ := innerSL ℝ V
    have h (n : ℕ) : test (v' (σ n)) ≤ ‖V‖ * C :=
      (real_inner_le_norm V (v' (σ n))).trans
        (mul_le_mul_of_nonneg_left (hnorm (σ n)) (norm_nonneg _))
    have hb := le_of_tendsto' (hweak test) h
    change inner ℝ V V ≤ ‖V‖ * C at hb
    rw [real_inner_self_eq_norm_mul_norm] at hb
    have hV : ‖V‖ ≤ C := by
      rcases (norm_nonneg V).eq_or_lt with hz | hp
      · exact hz.symm.trans_le ((norm_nonneg (v' 0)).trans (hnorm 0))
      · exact le_of_mul_le_mul_left hb hp
    rw [PiLp.norm_eq_of_L2] at hV
    exact hV

end SpontaneousStochasticity.Domain
