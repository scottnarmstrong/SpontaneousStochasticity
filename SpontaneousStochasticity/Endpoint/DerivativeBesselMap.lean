module

public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Continuity of the directional derivative between Bessel representatives -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function MeasureTheory TemperedDistribution LineDeriv
open scoped ENNReal SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ

/-- The order drop under a directional derivative acts continuously on
the L² representatives of the Bessel potentials, at any real order. -/
theorem exists_bessel_derivative_clm (s : ℝ) (m : E) :
    ∃ T : L² →L[ℂ] L², ∀ (u : L²) (D : 𝓢'(E, ℂ)),
      B s D = ι₂ u → B (s - 1) (lineDerivOp m D) = ι₂ (T u) := by
  let L : L² →L[ℂ] 𝓢'(E, ℂ) :=
    B (s - 1) ∘L lineDerivOpCLM ℂ 𝓢'(E, ℂ) m ∘L B (-s) ∘L ι₂
  have hinj : Injective (ι₂ : L² → 𝓢'(E, ℂ)) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  have hB (u : L²) : B s (B (-s) (ι₂ u)) = ι₂ u := by
    rw [besselPotential_besselPotential_apply, neg_add_cancel, besselPotential_zero,
      ContinuousLinearMap.id_apply]
  have hEx (u : L²) : ∃! v : L², L u = ι₂ v := by
    have hu : MemSobolev s 2 (B (-s) (ι₂ u)) := ⟨u, hB u⟩
    obtain ⟨v, hv⟩ := hu.lineDerivOp (m := m)
    exact ⟨v, hv, fun z hz => hinj (hz.symm.trans hv)⟩
  let T₀ (u : L²) : L² := Classical.choose (hEx u)
  have hT (u : L²) : L u = ι₂ (T₀ u) := (Classical.choose_spec (hEx u)).1
  let T : L² →ₗ[ℂ] L² :=
    { toFun := T₀
      map_add' := fun u v => hinj (by
        change ι₂ (T₀ (u + v)) = ι₂ (T₀ u + T₀ v)
        rw [← hT, map_add, hT, hT, map_add])
      map_smul' := fun c u => hinj (by
        change ι₂ (T₀ (c • u)) = ι₂ (c • T₀ u)
        rw [← hT, map_smul, hT, map_smul]) }
  have hgraph : IsClosed (T.graph : Set (L² × L²)) := by
    have he : (T.graph : Set (L² × L²)) = {p | L p.1 = ι₂ p.2} := by
      ext p
      change p ∈ T.graph ↔ L p.1 = ι₂ p.2
      rw [LinearMap.mem_graph_iff, hT]
      change p.2 = T₀ p.1 ↔ ι₂ (T₀ p.1) = ι₂ p.2
      rw [hinj.eq_iff, eq_comm]
    rw [he]
    exact isClosed_eq (L.continuous.comp continuous_fst) (ContinuousLinearMap.continuous (ι₂ : L² →L[ℂ] 𝓢'(E, ℂ)) |>.comp continuous_snd)
  refine ⟨⟨T, T.continuous_of_isClosed_graph hgraph⟩, fun u D hD => ?_⟩
  have hD' : D = B (-s) (ι₂ u) := by
    have h := congrArg (B (-s)) hD
    simpa only [besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
      ContinuousLinearMap.id_apply] using h
  rw [hD']
  exact hT u

end SpontaneousStochasticity.Endpoint
