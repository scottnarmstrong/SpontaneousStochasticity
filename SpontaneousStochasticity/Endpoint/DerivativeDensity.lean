module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Distributional derivatives of smooth densities with L² derivatives -/

public section

namespace SpontaneousStochasticity.Endpoint

open MeasureTheory TemperedDistribution LineDeriv
open scoped ENNReal SchwartzMap ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "L²" => Lp (α := E) ℂ 2 volume

/-- Identification of the distributional directional derivative with its
classical L² density, allowing arbitrary L² representatives. -/
theorem lineDerivOp_toTemperedDistribution_eq_of_contDiff {u g : L²} {w : E → ℂ}
    (hw : ContDiff ℝ 1 w) (hu : (u : E → ℂ) =ᵐ[volume] w) (m : E)
    (hg : (g : E → ℂ) =ᵐ[volume] fun x => fderiv ℝ w x m) :
    lineDerivOp m (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution g := by
  ext1 φ
  rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  have hwL : MemLp w 2 volume := MemLp.ae_eq hu (Lp.memLp u)
  have hgL : MemLp (fun x => fderiv ℝ w x m) 2 volume := MemLp.ae_eq hg (Lp.memLp g)
  have hφL : MemLp (φ : E → ℂ) 2 volume := φ.memLp _ _
  have hφ'L : MemLp (fun x => fderiv ℝ (φ : E → ℂ) x m) 2 volume := by
    rw [← show ((lineDerivOp m φ : 𝓢(E, ℂ)) : E → ℂ) =
      fun x => fderiv ℝ (φ : E → ℂ) x m from funext (SchwartzMap.lineDerivOp_apply_eq_fderiv m φ)]
    exact (lineDerivOp m φ : 𝓢(E, ℂ)).memLp 2 volume
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := m) (μ := volume)
    (hφ'L.integrable_mul hwL) (hφL.integrable_mul hgL) (hφL.integrable_mul hwL)
    (fun x _ => φ.differentiable x) (fun x _ => hw.differentiable one_ne_zero x)
  rw [← integral_neg] at he
  calc
    _ = ∫ x, -(fderiv ℝ (φ : E → ℂ) x m * w x) ∂volume := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx, neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul, neg_mul]
    _ = ∫ x, φ x * fderiv ℝ w x m ∂volume := he.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx, smul_eq_mul]

end SpontaneousStochasticity.Endpoint
