module

public import SpontaneousStochasticity.EuclideanProjection.Extension

/-! # The whole-space projection bound with its exact L⁶⁴ operator norm -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection
open scoped ENNReal

/-- On the common domain, the L² gradient projection satisfies the bound
with the operator norm of its actual L⁶⁴ extension. -/
theorem euclideanGradientProjection_eLpNorm_le_norm64 {d : ℕ} (hd : 2 ≤ d)
    (f : SpatialVectorL2 d) (hf : MemLp (⇑f) 64 volume) :
    MemLp (⇑(euclideanGradientProjection d f)) 64 volume ∧
      eLpNorm (⇑(euclideanGradientProjection d f)) 64 volume ≤
        ‖euclideanGradientProjection64 hd‖ₑ * eLpNorm (⇑f) 64 volume := by
  let F : SpatialVectorL64 d := hf.toLp _
  let G := euclideanGradientProjection64 hd F
  have hF : (⇑F) =ᵐ[volume] ⇑f := hf.coeFn_toLp
  have hG : (⇑G) =ᵐ[volume] ⇑(euclideanGradientProjection d f) :=
    euclideanGradientProjection64_ae_eq hd F f hF
  refine ⟨(memLp_congr_ae hG).mp (Lp.memLp G), ?_⟩
  rw [← eLpNorm_congr_ae hF, ← eLpNorm_congr_ae hG, ← Lp.enorm_def, ← Lp.enorm_def]
  exact (euclideanGradientProjection64 hd).le_opENorm F

end SpontaneousStochasticity.Riesz
