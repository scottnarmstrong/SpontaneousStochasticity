module

public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import SpontaneousStochasticity.Endpoint.NegativeMultiplier
import SpontaneousStochasticity.Endpoint.PositiveMultiplier

/-! # The Hölder multiplier bound in real Sobolev coordinates -/

public section

namespace SpontaneousStochasticity.Endpoint

open Homogenization MeasureTheory TemperedDistribution
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ

/-- Bounded real Hölder multiplication for both signs of the order in
the whole-space Sobolev bound. The Hölder metric is the Euclidean metric
used by the Fourier norm. -/
theorem exists_hasSobolevNormLE_multiplier {θ β : ℝ} (hθ : 0 < θ) (hβ : θ < β)
    (hβ' : β ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Vec d → ℝ) (M : ℝ), 0 ≤ M → Continuous b →
      (∀ x, ‖b x‖ ≤ M) →
      (∀ x y : E, ‖b (WithLp.ofLp y) - b (WithLp.ofLp x)‖ ≤ M * ‖y - x‖ ^ β) →
      ∀ (f : Vec d → ℝ) (D : ℝ),
        (HasSobolevNormLE θ f D → HasSobolevNormLE θ (fun x => b x * f x) (C * M * D)) ∧
        (HasSobolevNormLE (-θ) f D → HasSobolevNormLE (-θ) (fun x => b x * f x) (C * M * D)) := by
  obtain ⟨Cpos, hCpos, hpos⟩ := exists_positive_bessel_multiplier («E» := E) hθ hβ hβ'
  obtain ⟨Cneg, hCneg, hneg⟩ := exists_positive_bessel_multiplier_clm («E» := E) hθ hβ hβ'
  let C := max Cpos Cneg
  refine ⟨C, hCpos.trans (le_max_left _ _), fun b M hM hb hb' hbh f D => ?_⟩
  let a := fun x : E => b (WithLp.ofLp x)
  have ha (x : E) : ‖a x‖ ≤ M := hb' _
  have hab : Continuous a := hb.comp (PiLp.continuous_ofLp 2 _)
  have hrepr (u w : L²) (hu : ∀ᵐ x : E ∂volume, u x = Complex.ofReal (f (WithLp.ofLp x)))
      (hw : ∀ᵐ x : E ∂volume, w x = a x • u x) :
      ∀ᵐ x : E ∂volume, w x = Complex.ofReal (b (WithLp.ofLp x) * f (WithLp.ofLp x)) := by
    filter_upwards [hu, hw] with x hx hx'
    rw [hx', hx, Complex.real_smul, ← Complex.ofReal_mul]
  constructor
  · rintro ⟨u, v, hu, hv, hD⟩
    obtain ⟨w, z, hw, hz, hzC⟩ := hpos a M hM ha hbh u v hv
    refine ⟨w, z, hrepr u w hu hw, hz, hzC.trans ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) hD
      (norm_nonneg _) (mul_nonneg (hCpos.trans (le_max_left _ _)) hM)
  · rintro ⟨u, v, hu, hv, hD⟩
    obtain ⟨T, hT, _, hTcompat⟩ := hneg a M hM ha hbh
    let g : E → ℂ := fun x => a x • u x
    have hg : MemLp g 2 volume := by
      apply (Lp.memLp u).of_le_mul (hab.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
      exact ae_of_all _ fun x => by
        change ‖a x • u x‖ ≤ _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (ha _) (norm_nonneg _)
    let w := hg.toLp g
    let z := ContinuousLinearMap.adjoint T v
    have hw : (w : E → ℂ) =ᵐ[volume] g := hg.coeFn_toLp
    refine ⟨w, z, hrepr u w hu hw, hTcompat u w v hw hv, ?_⟩
    have he : ‖ContinuousLinearMap.adjoint T‖ = ‖T‖ := ContinuousLinearMap.adjoint.norm_map T
    exact ((ContinuousLinearMap.adjoint T).le_opNorm v).trans (mul_le_mul
      (he.trans_le (hT.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hM))) hD
      (norm_nonneg _) (mul_nonneg (hCneg.trans (le_max_right _ _)) hM))

end SpontaneousStochasticity.Endpoint
