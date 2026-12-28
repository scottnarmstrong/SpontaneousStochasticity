module

public import SpontaneousStochasticity.Gaussian.Nondeg.Chaos.Pullback
public import SpontaneousStochasticity.Gaussian.Nondeg.Chaos.Spatial

/-!
# The spatial isometry on the first chaos

The spatial realization of the noise coefficients turns each generator into
the corresponding antisymmetric spatial test.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization MeasureTheory
open scoped ContDiff

variable {d : ℕ} {psi : Vec d → ℝ}

/-- The first chaos embeds isometrically into L² of the ordered entries and space. -/
noncomputable def chaosIsometry (hpsi : IsShellProfile d psi) (gamma a : ℝ) :
    firstChaos hpsi gamma a →ₗᵢ[ℝ] GaussianNoiseSpatialL2 d :=
  (gaussianNoiseSpatialIsometry d).comp (chaosCoefficientIsometry hpsi gamma a)

/-- The antisymmetric spatial test of one matrix entry. -/
noncomputable def chaosSpatialTest (i k : Fin d) (f : GaussianSpatialL2 d) :
    GaussianNoiseSpatialL2 d :=
  gaussianNoiseSpatialIsometry d (matrixNoiseTest i k f)

theorem ae_chaosSpatialTest (i k : Fin d) (f : GaussianSpatialL2 d) :
    chaosSpatialTest i k f =ᵐ[(Measure.count : Measure (Fin d × Fin d)).prod (volume : Measure (Vec d))]
      fun z => (1 / Real.sqrt 2) *
        ((if z.1 = (i, k) then f z.2 else 0) - (if z.1 = (k, i) then f z.2 else 0)) := by
  classical
  rw [chaosSpatialTest, matrixNoiseTest, map_smul, map_sub]
  filter_upwards [Lp.coeFn_smul (1 / Real.sqrt 2)
      (gaussianNoiseSpatialIsometry d (gaussianNoiseEntryTest i k f) -
        gaussianNoiseSpatialIsometry d (gaussianNoiseEntryTest k i f)),
    Lp.coeFn_sub (gaussianNoiseSpatialIsometry d (gaussianNoiseEntryTest i k f))
        (gaussianNoiseSpatialIsometry d (gaussianNoiseEntryTest k i f)),
    ae_gaussianNoiseSpatialIsometry_entry i k f, ae_gaussianNoiseSpatialIsometry_entry k i f]
    with z h1 h2 h3 h4
  rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4]
  rfl

theorem chaosIsometry_point (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (x : Vec d) (i k : Fin d) :
    chaosIsometry hpsi gamma a
      ⟨gaussianChaosPoint hpsi gamma a x i k, gaussianChaosPoint_mem_firstChaos hpsi gamma a x i k⟩ =
      a • chaosSpatialTest i k (profileTranslateLp hpsi x) := by
  change gaussianNoiseSpatialIsometry d (chaosCoefficientIsometry hpsi gamma a _) = _
  rw [chaosCoefficientIsometry_point, map_smul, chaosSpatialTest]

theorem chaosIsometry_entry (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (i k : Fin d) {h : Vec d → ℝ} (hc : ContDiff ℝ ∞ h) (hp : IsProbeR h) :
    chaosIsometry hpsi gamma a
      ⟨gaussianChaosEntry hpsi gamma a i k hp, gaussianChaosEntry_mem_firstChaos hpsi gamma a i k hc hp⟩ =
      a • chaosSpatialTest i k (gaussianProfileProbeTest hpsi h) := by
  change gaussianNoiseSpatialIsometry d (chaosCoefficientIsometry hpsi gamma a _) = _
  rw [chaosCoefficientIsometry_entry hpsi gamma a i k hc hp, map_smul, chaosSpatialTest]

end SpontaneousStochasticity.Gaussian
